// ==UserScript==
// @name         LINUXDO 拟人阅读助手（精简版）
// @namespace    https://linux.do/
// @version      2.6.0
// @description  逐层慢滚阅读 LINUXDO / Discourse 帖子，按楼层字数停留；真实滚动让论坛原生记录已读，不伪造任何请求。列表↔帖子自动循环。
// @author       WorkBuddy
// @homepage     https://github.com/wuwenyao/linuxdo-human-reader
// @updateURL    https://raw.githubusercontent.com/wuwenyao/linuxdo-human-reader/main/linuxdo-human-reader.user.js
// @downloadURL  https://raw.githubusercontent.com/wuwenyao/linuxdo-human-reader/main/linuxdo-human-reader.user.js
// @match        https://linux.do/*
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_registerMenuCommand
// @grant        unsafeWindow
// @run-at       document-idle
// @noframes
// ==/UserScript==

/*
 * v2 重写说明（针对"话题内读不如第一版"）：
 *   之前把"蓝点判定"当成了流程开关——判定一错就跳过所有楼层、唰一下滚到底，
 *   于是出现"已读 0 / 滚太快 / 不像手工读"。
 *   v2 反过来：主流程只按"楼层号顺序 + 慢滚 + 按字数停留"逐层推进，
 *   蓝点判定只用于【计数】和【起点定位】，绝不决定是否读某一层、也不触发跳滚。
 *   这样无论蓝点 DOM 判定准不准，阅读行为都稳定是第一版那种逐层慢读。
 */

(function () {
  'use strict';

  // 换命名空间：浏览器里旧版本存的一堆参数不再生效，避免再次被污染
  const NS = 'lhr2_';
  // 油猴沙箱里访问不到页面自己的 JS 全局（Discourse 路由等），统一用页面 window
  const PW = (typeof unsafeWindow !== 'undefined' && unsafeWindow)
    ? (unsafeWindow.wrappedJSObject || unsafeWindow)
    : (window.wrappedJSObject || window);
  const CFG = {
    stepMin: 18,       // 滚轮单步最小像素
    stepMax: 48,       // 滚轮单步最大像素
    batchMin: 3,       // 每批最少楼层数（同屏一起读）
    batchMax: 6,       // 每批最多楼层数（同屏一起读）
    screenFill: 0.72,  // 一批最多占视口高度的比例（保证整批蓝点在屏内）
    minDwell: 2200,    // 一批最短停留 ms
    maxDwell: 9000,    // 一批最长停留 ms
    dotWait: 5000,     // 观察蓝点消失的最长 ms
    requireDotGone: true, // 蓝点没变色就暂停，不把它算作已读、不往下推进
    stuckRetries: 2,   // 蓝点没变色且检测到 429 时，退避后重试本批的轮数
    cooldown: 45000,   // 429 基础冷却 ms
    autoLoop: true,    // 列表↔帖子循环
  };
  Object.keys(CFG).forEach(k => {
    const v = GM_getValue(NS + k, CFG[k]);
    if (typeof v === typeof CFG[k]) CFG[k] = v;
  });
  const saveCfg = () => Object.keys(CFG).forEach(k => GM_setValue(NS + k, CFG[k]));

  const st = {
    running: false, stop: false, paused: false,
    readCount: 0, dotConfirmed: 0, guessCount: 0,
    stuckNums: [],                     // 蓝点没变色而卡住的楼层号
    seen: new Set(), nextNum: 0, total: 0,
    note: '', rateHits: 0, coolUntil: 0,
    pageMode: '',                      // 当前任务类型：'topic' 阅读 / 'list' 挑帖；滚动前用它校验页面
  };
  let daily = loadDaily();
  function todayStr() { return new Date().toISOString().slice(0, 10); }
  function loadDaily() {
    const d = GM_getValue(NS + 'daily', null);
    return (d && d.date === todayStr()) ? d : { date: todayStr(), topics: 0, posts: 0 };
  }
  function bump(field, n) { daily[field] = (daily[field] || 0) + n; GM_setValue(NS + 'daily', daily); }

  // ── 基础工具 ─────────────────────────────────────────────
  const STOP = Symbol('stop');
  const aborted = () => st.stop;
  function wait(ms) {
    return new Promise((resolve, reject) => {
      let left = ms;
      (function tick() {
        if (st.stop) return reject(STOP);
        if (left <= 0) return resolve();
        const t = Math.min(120, left); left -= t;
        setTimeout(tick, t);
      })();
    });
  }
  function rand(a, b) { if (b < a) { const t = a; a = b; b = t; } return Math.random() * (b - a) + a; }
  function irand(a, b) { return Math.round(rand(a, b)); }

  // ── DOM 探测 ─────────────────────────────────────────────
  function postNum(el) {
    if (!el) return -1;
    const m = String(el.id || '').match(/post_(\d+)/);
    if (m) return parseInt(m[1], 10);
    const d = el.getAttribute && el.getAttribute('data-post-number');
    return (d && /^\d+$/.test(d)) ? parseInt(d, 10) : -1;
  }
  function collectPosts() {
    const sels = ['article[id^="post_"]', 'article.topic-post', '.topic-post', '[data-post-id]'];
    let els = [];
    for (const s of sels) { els = Array.from(document.querySelectorAll(s)); if (els.length) break; }
    const seen = new Set(), out = [];
    for (const el of els) {
      const num = postNum(el);
      if (num > 0 && !seen.has(num)) { seen.add(num); out.push({ el, num }); }
    }
    return out.sort((a, b) => a.num - b.num);
  }

  // ── 页面类型判定（列表页与帖子页是两套完全不同的操作，必须先分清） ──
  // 帖子页底部的"推荐话题"也是列表 DOM，所以绝不能靠 DOM 里有没有列表行来判断；
  // 帖子页以路径 /t/ 为准，列表页以路径白名单 + 主列表容器为准。
  const LIST_PATH = /^\/($|latest|unseen|new|top|hot|categories|read|posted|bookmarks|search|tags|tag\/|c\/|category\/)/;
  function isTopicPage() {
    let p = '';
    try { p = String(location.pathname || ''); } catch (e) { return false; }
    return /^\/t\//.test(p);
  }
  function isListPage() {
    let p = '';
    try { p = String(location.pathname || ''); } catch (e) { return false; }
    if (/^\/t\//.test(p)) return false;   // 帖子页（含底部推荐列表）不是列表页
    if (LIST_PATH.test(p)) return true;
    // 其他自定义列表页：必须存在主列表容器且已有话题行
    const pane = document.querySelector('#list-area, .list-area, .contents .topic-list, table.topic-list');
    return !!(pane && pane.querySelector('tr.topic-list-item, .topic-list-item, tr[id^="topic_"]'));
  }
  function pageKind() {
    if (isTopicPage()) return 'topic';
    if (isListPage()) return 'list';
    return 'other';
  }
  // 滚前校验：当前页面和正在执行的任务类型不一致就立即停手
  function pageGuard() {
    const mode = st.pageMode;
    if (!mode) return true;              // 未开始任务（含独立测试）不拦截
    if (mode === 'topic') return isTopicPage();
    if (mode === 'list') return isListPage();
    return true;
  }

  // 蓝点判定（Discourse 官方规则：.read-state 无 .read 类 = 未读）
  // 只用于【计数】与【起点定位】，不控制是否读某一层。
  function resolveDot(postEl) {
    let rs = postEl.querySelector('.read-state');
    if (!rs) {
      const num = postNum(postEl);
      if (num > 0) {
        const all = document.querySelectorAll('.read-state');
        for (const r of all) {
          const host = r.closest('article[id^="post_"], [data-post-number]');
          if (host && postNum(host) === num) { rs = r; break; }
        }
      }
    }
    return rs;
  }
  function isUnread(postEl) {
    const rs = resolveDot(postEl);
    if (!rs) {
      const c = String(postEl.className || '');
      return /\bunread\b/.test(c) || /\bnew-post\b/.test(c);
    }
    const tokens = String(rs.className || '').split(/\s+/);
    if (tokens.indexOf('read') >= 0) return false;   // 明确已读
    try {
      const cs = getComputedStyle(rs);
      if (cs.visibility === 'hidden' || parseFloat(cs.opacity) === 0) return false;
    } catch (e) { /* ignore */ }
    return true;                                     // 无 .read = 未读
  }

  // 起点：第一个带蓝点的楼层；都没有则用当前视口所在楼层
  function startNum() {
    const posts = collectPosts();
    if (!posts.length) return 0;
    for (const p of posts) if (isUnread(p.el)) return p.num;
    if (window.scrollY > 60) {
      const y = window.innerHeight * 0.22;
      for (const p of posts) if (p.el.getBoundingClientRect().top >= y) return p.num;
    }
    return posts[0].num;
  }

  // ── 429 检测与退避 ───────────────────────────────────────
  const RATE = /429|too many requests|rate.?limit|请求(过于|太)频繁|操作(过于|太)频繁|稍后再试|请稍后|slow down|超出限制/i;
  function rateLimited() {
    const sels = ['.alert', '.alert-error', '.alert-warning', '.toasts', '[role="alert"]',
                  '#feedback-message', '.d-toast', '.bootbox', '.modal'];
    let txt = '';
    for (const s of sels) for (const el of document.querySelectorAll(s)) {
      try { if (el.offsetParent !== null || getComputedStyle(el).position === 'fixed') txt += ' ' + (el.textContent || ''); }
      catch (e) { /* ignore */ }
    }
    return RATE.test(txt);
  }
  async function cooldown() {
    st.rateHits++;
    const ms = Math.min(300000, CFG.cooldown * Math.pow(1.8, st.rateHits - 1) * rand(0.85, 1.15));
    st.coolUntil = Date.now() + ms;
    note('⏳ 429 冷却 ' + Math.ceil(ms / 1000) + 's');
    log('检测到 429，退避 ' + Math.ceil(ms / 1000) + 's');
    try { await wait(ms); } catch (e) { if (e === STOP) throw e; }
    st.coolUntil = 0;
    if (!rateLimited()) st.rateHits = 0;
  }

  // ── 拟人滚动（小步、带停顿、只向下为主） ────────────────
  async function roll(dy) {
    const lo = Math.max(4, Math.min(CFG.stepMin, CFG.stepMax));
    const hi = Math.max(lo + 1, Math.max(CFG.stepMin, CFG.stepMax));
    let left = dy;
    while (Math.abs(left) >= 1 && !st.stop) {
      if (!pageGuard()) break;           // 滚前校验：页面类型不对，绝不再滚
      const chunk = Math.min(Math.abs(left), irand(lo, hi));
      window.scrollBy(0, Math.sign(left) * chunk);
      left -= Math.sign(left) * chunk;
      await wait(Math.random() < 0.12 ? rand(320, 780) : rand(90, 230));
    }
  }
  async function scrollToY(goal, allowUp) {
    const maxY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
    goal = Math.max(0, Math.min(goal, maxY));
    if (!allowUp) goal = Math.max(window.scrollY, goal);   // 主流程只向下
    let guard = 0;
    while (!st.stop && guard++ < 400) {
      if (!pageGuard()) break;
      const d = goal - window.scrollY;
      if (Math.abs(d) < 10) break;
      await roll(Math.sign(d) * Math.min(Math.abs(d), 420));
    }
  }
  async function scrollToEl(el, allowUp) {
    const target = window.scrollY + el.getBoundingClientRect().top - window.innerHeight * 0.2;
    await scrollToY(target, allowUp);
  }
  // 滚到让整批蓝点都落在屏内：
  //  - 普通批次：把最后一层底部对齐到视口 88% 处，整批都在屏内
  //  - 超高楼层（单层就超过一屏）：顶部对齐到视口 8% 处，保证右侧蓝点可见
  //  正常情况下只向下滚；只有懒加载的新楼层被插到当前视口上方时，才允许小幅回滚把它带回屏内。
  async function scrollToBatch(batch) {
    if (!batch.length) return;
    const vh = window.innerHeight;
    let totalH = 0;
    for (const p of batch) totalH += Math.max(0, p.el.getBoundingClientRect().height);
    const firstTop = batch[0].el.getBoundingClientRect().top;
    let target;
    if (totalH > vh * 0.9) {
      target = window.scrollY + firstTop - vh * 0.08;
    } else {
      const bottom = batch[batch.length - 1].el.getBoundingClientRect().bottom;
      target = window.scrollY + bottom - vh * 0.88;
    }
    const needUp = firstTop < 0 || target < window.scrollY - 30;
    await scrollToY(target, needUp);
  }
  // 从待读楼层里挑一批"能同时放进一个屏幕"的楼层：
  // 按实际 DOM 高度累加，超过视口可用高度就停；这样整批蓝点同屏，一起停留、一起消失。
  function pickBatch(todo) {
    if (!todo.length) return [];
    const usable = window.innerHeight * Math.max(0.4, Math.min(0.9, CFG.screenFill));
    const lo = Math.max(1, Math.min(CFG.batchMin, CFG.batchMax));
    const hi = Math.max(lo, Math.max(CFG.batchMin, CFG.batchMax));
    const want = irand(lo, hi);
    const batch = [];
    let used = 0;
    for (const p of todo) {
      const r = p.el.getBoundingClientRect();
      const h = r.height > 0 ? r.height : 260;   // 未渲染的给个估算高度
      if (batch.length && used + h > usable) break;  // 再放就超出屏幕 → 本批到此为止
      batch.push(p);
      used += h;
      if (batch.length >= want) break;
    }
    return batch;
  }
  // 滚到底并等待懒加载：平滑滑向底部（一旦发现新内容立刻停，避免冲过头），
  // 到底后轮询等待新条目出现；仅在确认没有新内容时才返回 false。
  // measure: 统计当前已有条目数的函数（帖子数 / 列表行数）
  async function bottomLoadMore(measure, timeout) {
    const before = measure();
    const t0 = Date.now();
    const limit = typeof timeout === 'number' ? timeout : 4500;
    let guard = 0;
    // 平滑滑向底部：离底部远时步幅大、节奏快，临近底部收小；仍是一段段滚，不瞬跳
    while (!st.stop) {
      if (!pageGuard()) return false;
      if (measure() > before) return true;
      const maxY = Math.max(0, document.documentElement.scrollHeight - window.innerHeight);
      const left = maxY - window.scrollY;
      if (left <= 8) break;
      if (++guard > 240) break;
      const span = Math.max(36, Math.min(180, left * 0.18));
      const chunk = Math.min(left, irand(Math.max(20, Math.round(span * 0.55)), Math.round(span)));
      window.scrollBy(0, chunk);
      await wait(Math.random() < 0.06 ? rand(180, 360) : rand(55, 135));
    }
    if (st.stop) return false;
    // 到底后等懒加载渲染；期间若文档又变长，只贴着底部跟一点，不冲过新内容
    let nudged = 0;
    while (!st.stop && Date.now() - t0 < limit) {
      if (!pageGuard()) return false;
      if (measure() > before) return true;
      await wait(rand(380, 720));
      if (measure() > before) return true;
      const left = Math.max(0, document.documentElement.scrollHeight - window.innerHeight) - window.scrollY;
      if (left > 16) {
        window.scrollBy(0, Math.min(left, irand(50, 140)));
        await wait(rand(160, 320));
        continue;
      }
      if (Date.now() - t0 > 1600 && nudged < 2) {
        nudged++;
        window.scrollBy(0, irand(8, 20));   // 贴底轻推，触发无限滚动
        await wait(rand(160, 320));
      }
    }
    return !st.stop && measure() > before;
  }

  // 整批停留：按批内最长楼层的字数定停留（同屏一起看），长楼层多留一会儿
  async function dwellBatch(batch) {
    let maxLen = 0;
    for (const p of batch) {
      const t = String(p.el.innerText || p.el.textContent || '').trim();
      if (t.length > maxLen) maxLen = t.length;
    }
    const want = 1800 + (Math.min(maxLen, 5000) / 100) * 1200;
    const lo = Math.min(CFG.minDwell, CFG.maxDwell), hi = Math.max(CFG.minDwell, CFG.maxDwell);
    const total = Math.max(lo, Math.min(hi, want * rand(0.85, 1.15)));
    const t0 = Date.now();
    while (!st.stop && Date.now() - t0 < total) {
      if (Math.random() < 0.2) window.scrollBy(0, irand(2, 10)); // 偶尔向下微调，幅度很小，蓝点仍在屏内
      await wait(rand(240, 560));
    }
  }

  // 同时观察整批蓝点：返回 { gone, stuck, saw429, initialUnread }
  //   gone  = 蓝点已消失（或起点本就没蓝点=已读）的楼层号集合
  //   stuck = 到观察结束仍未变色的楼层号（起点是未读的）
  //   saw429 = 观察期间是否撞到限流
  //   initialUnread = 起点时就是未读的楼层号（区分“本来已读”与“亲眼看到消失”）
  async function watchBatch(batch) {
    const gone = new Set();
    const pending = batch.filter(p => isUnread(p.el)).map(p => p.num);
    const initialUnread = pending.slice();
    // 起点就没蓝点的楼层，直接算已确认（本来已读）
    for (const p of batch) if (pending.indexOf(p.num) < 0) gone.add(p.num);
    const t0 = Date.now();
    let rateAt = 0, saw429 = false;
    while (!st.stop && pending.length && Date.now() - t0 < CFG.dotWait) {
      for (let i = pending.length - 1; i >= 0; i--) {
        const num = pending[i];
        const p = batch.filter(x => x.num === num)[0];
        if (p && !isUnread(p.el)) { gone.add(num); pending.splice(i, 1); }
      }
      if (Date.now() - rateAt > 1500) {
        rateAt = Date.now();
        if (rateLimited()) saw429 = true;   // 只标记，退避由外层统一处理，避免双重冷却
      }
      if (pending.length) await wait(CFG.pollMs || 300);
    }
    return { gone, stuck: pending.slice(), saw429, initialUnread };
  }

  // ── 核心：逐层慢读（只在帖子页执行） ────────────────────
  async function readTopic() {
    if (!isTopicPage()) {
      log('当前不在帖子页，取消阅读');
      return false;
    }
    st.pageMode = 'topic';
    try { return await readTopicBody(); }
    finally { st.pageMode = ''; }
  }
  async function readTopicBody() {
    const posts0 = collectPosts();
    const first = startNum();
    if (!first) { log('没有找到楼层'); return false; }
    st.seen.clear();
    st.nextNum = first;
    st.total = posts0.length;
    log('开读：共 ' + posts0.length + ' 层，从第 ' + first + ' 层开始（分批同屏阅读）');
    ui();

    // 先把起点楼层带入视口（仅此一次允许向上），之后全程向下
    const firstPost = posts0.filter(p => p.num === first)[0];
    if (firstPost) await scrollToEl(firstPost.el, true);

    let guard = 0, reachedBottom = false;
    while (!st.stop) {
      if (!isTopicPage()) { log('已离开帖子页，停止阅读'); return false; }
      if (++guard > 2000) { log('达到安全上限，收尾'); break; }
      const posts = collectPosts();
      if (posts.length > st.total) st.total = posts.length;

      // 按楼层号顺序取待读楼层，挑一批能同屏的，一起读、一起等蓝点消失。
      // 关键：不依赖蓝点判定决定读哪些层——判定错了也会逐批读下去。
      const todo = posts.filter(p => p.num >= st.nextNum && !st.seen.has(p.num));
      if (todo.length) {
        const batch = pickBatch(todo);   // 一批 3~6 层，且总高度不超过一屏
        const lo = batch[0].num, hi = batch[batch.length - 1].num;
        batch.forEach(p => st.seen.add(p.num));
        note('阅读第 ' + lo + (hi > lo ? '–' + hi : '') + ' 层（' + batch.length + ' 层同屏）…');
        ui();

        // 观察本批蓝点；若没变色，先原地重试，仍不变色则停下（最多 stuckRetries 轮）
        let watch = null;
        for (let attempt = 0; attempt <= CFG.stuckRetries; attempt++) {
          await scrollToBatch(batch);    // 小步慢滚，让整批蓝点都落在屏内
          if (st.stop) break;
          await dwellBatch(batch);       // 同屏一起停留（按最长楼层定）
          if (st.stop) break;

          watch = await watchBatch(batch);
          if (st.stop) break;
          if (!watch.stuck.length) break;                 // 全变色 → 继续
          if (!watch.saw429 && !rateLimited()) break;     // 没变色但不是 429 → 直接停，不重试
          if (attempt >= CFG.stuckRetries) break;         // 重试次数用尽
          log('第 ' + lo + '–' + hi + ' 层蓝点未变色且疑似 429，退避后重试（' + (attempt + 1) + '/' + CFG.stuckRetries + '）');
          await cooldown();
          if (st.stop) break;
        }
        if (st.stop) break;
        if (!watch) continue;

        // 蓝点没变色 → 停下：不算已读、不推进楼层、不回列表，停在当前批等待人工处理
        if (watch.stuck.length && CFG.requireDotGone) {
          st.stuckNums = watch.stuck.slice();
          st.paused = true;
          // 撤销这批的“已看”标记，续读时能重读
          batch.forEach(p => st.seen.delete(p.num));
          st.nextNum = lo;
          const bad = watch.stuck.join(',');
          note('⏸ 蓝点未变色，已停在第 ' + bad + ' 层');
          log('第 ' + bad + ' 层蓝点始终未变色，已停下。检查 429 / 论坛未读标记后点“开始”续读');
          ui();
          return false;   // 不推进、不回列表
        }

        // 蓝点已消失（或本来已读）→ 计入已读，推进楼层
        for (const p of batch) {
          if (watch.gone.has(p.num)) {
            if (watch.initialUnread.indexOf(p.num) >= 0) st.dotConfirmed++;
            st.readCount++;
          } else if (watch.stuck.length && !CFG.requireDotGone && isUnread(p.el)) {
            st.guessCount++;
            st.readCount++;
          }
        }
        bump('posts', batch.length);
        st.nextNum = hi + 1;
        note('');
        ui();
        continue;
      }

      // 当前已加载楼层都读过：平滑滚到底，等懒加载出新楼层
      note('向下滚动，加载更多楼层…');
      ui();
      const more = await bottomLoadMore(() => collectPosts().length, 3200);
      if (st.stop) break;
      if (more) continue;            // 懒加载出了新楼层 → 回到主循环继续读
      reachedBottom = true;
      log('已到底，未再有新楼层，本篇读完');
      break;
    }

    if (st.stop) return false;
    note('小蓝点已刷完，等待最终同步…');
    ui();
    if (!reachedBottom) await bottomLoadMore(() => collectPosts().length, 2000);
    await wait(rand(1200, 2200));    // 停在底部片刻，让 Discourse 完成最终已读同步
    return true;
  }

  // ── 站内无刷新（SPA）导航 ────────────────────────────────
  // 走 Ember/Discourse 路由切换页面，不整页刷新。返回是否已成功改变 URL。
  async function spaGo(href) {
    let u;
    try { u = new URL(href, location.origin); } catch (e) { return false; }
    const path = u.pathname + u.search + u.hash;
    const start = location.pathname + location.search;
    const changed = () => (location.pathname + location.search) !== start;
    const waitChange = async (tries) => {
      for (let i = 0; i < tries && !st.stop; i++) {
        if (changed()) return true;
        await wait(70);
      }
      return changed();
    };

    // 1) Ember / Discourse 路由服务（最可靠，纯 SPA）
    //    入口兼容：Discourse.router / Discourse.__container__ / require('discourse/app').__container__
    try {
      let router = null;
      const D = PW.Discourse;
      if (D && D.router && typeof D.router.transitionTo === 'function') router = D.router;
      if (!router) {
        let c = (D && D.__container__) || PW.__container__ || null;
        if (!c && typeof PW.require === 'function') {
          try {
            const app = PW.require('discourse/app');
            const dft = app && (app.default || app);
            if (dft && dft.__container__) c = dft.__container__;
          } catch (e) { /* ignore */ }
        }
        if (c && typeof c.lookup === 'function') router = c.lookup('service:router');
      }
      if (router && typeof router.transitionTo === 'function') {
        try { router.transitionTo(path); } catch (e) { console.warn('[拟人阅读] router.transitionTo 失败', e); }
        if (await waitChange(25)) return true;
      }
    } catch (e) { /* ignore */ }

    // 2) 旧版 DiscourseURL.routeTo（若全局/模块可用）
    try {
      let du = PW.DiscourseURL;
      if (!du && typeof PW.require === 'function') {
        const m = PW.require('discourse/lib/url');
        du = m && (m.default || m);
      }
      if (du && typeof du.routeTo === 'function') {
        du.routeTo(path);
        if (await waitChange(15)) return true;
      }
    } catch (e) { /* ignore */ }

    // 3) pushState + popstate：交给 Ember 的 HistoryLocation 处理
    try {
      const H = PW.history || history;
      H.pushState({}, '', path);
      const W = PW.dispatchEvent ? PW : window;
      const Ev = PW.PopStateEvent || PopStateEvent;
      W.dispatchEvent(new Ev('popstate', { state: {} }));
      if (await waitChange(20)) return true;
    } catch (e) { /* ignore */ }

    return false;
  }

  // 模拟真人点击链接：做鼠标移动/按下/抬起/点击动作，但拦住浏览器默认整页跳转；
  // 站点自己的 SPA 处理器没接管时，用 spaGo 显式走站内路由。全程不刷新页面。
  async function navigateTo(href, linkEl) {
    let target = href;
    try { const u = new URL(href, location.origin); target = u.pathname + u.search; } catch (e) {}
    const start = location.pathname + location.search;

    if (linkEl) {
      const block = (e) => e.preventDefault();
      try { linkEl.scrollIntoView({ behavior: 'smooth', block: 'center' }); } catch (e) {}
      await wait(rand(320, 700));
      const r = linkEl.getBoundingClientRect();
      const x = r.left + r.width / 2 + rand(-6, 6), y = r.top + r.height / 2 + rand(-4, 4);
      const base = { bubbles: true, cancelable: true, view: window, clientX: x, clientY: y, button: 0 };
      const fire = (type, extra) => { try { linkEl.dispatchEvent(new MouseEvent(type, Object.assign({}, base, extra || {}))); } catch (e) {} };
      linkEl.addEventListener('click', block, false);
      fire('mouseover'); fire('mousemove');
      await wait(rand(80, 180));
      fire('mousedown');
      await wait(rand(50, 130));
      fire('mouseup');
      fire('click');
      await wait(rand(80, 160));
      linkEl.removeEventListener('click', block, false);
      if (st.stop) return false;
      // 等站点自己接管这次点击（URL 变化）
      for (let i = 0; i < 12 && !st.stop; i++) {
        const now = location.pathname + location.search;
        if (now === target || now !== start) break;
        await wait(70);
      }
      if (location.pathname + location.search === target) return true;
    }
    if (st.stop) return false;
    return await spaGo(href);
  }

  async function goList(backTo) {
    if (/\/t\//.test(backTo)) backTo = 'https://linux.do/latest';
    let path = '/latest';
    try { path = new URL(backTo, location.origin).pathname || '/latest'; } catch (e) {}
    const findLink = () => {
      const cands = Array.from(document.querySelectorAll('a[href]')).filter(a => {
        try { const u = new URL(a.href, location.origin); return u.origin === location.origin && u.pathname === path; }
        catch (e) { return false; }
      });
      const inNav = a => !!a.closest('.sidebar-wrapper, #d-sidebar, .sidebar-container, #navigation-bar, #d-header, .nav-pills, .nav-link-container, .menu-panel, .user-menu');
      return cands.find(a => inNav(a) && a.offsetParent !== null) ||
             cands.find(a => a.offsetParent !== null) ||
             cands.find(a => inNav(a)) || cands[0] || null;
    };
    let link = findLink();
    if (!link) {
      const burger = document.querySelector('#toggle-hamburger-menu, .header-sidebar-toggle, [data-sidebar-toggle]');
      if (burger) { try { burger.click(); await wait(500); } catch (e) {} link = findLink(); }
    }
    const ok = await navigateTo(backTo, link);
    if (!ok && /\/t\//.test(location.pathname)) {
      note('⚠ 未能无刷新返回列表');
      log('未能无刷新返回列表，停在当前页（未刷新）。可手动点左侧列表，或点“开始”继续');
      ui();
      return;
    }
    // 等页面真正切离帖子页
    for (let i = 0; i < 25 && !st.stop; i++) {
      if (!/\/t\//.test(location.pathname)) break;
      await wait(120);
    }
    if (!st.stop && !/\/t\//.test(location.pathname)) {
      log('已回到列表页（无刷新）');
      lastPath = location.pathname;
      // onRoute 可能被 busy/loopBusy 挡掉，这里兜底启动挑下一篇
      setTimeout(() => { if (!st.stop && !busy && !loopBusy) tryLoop(); }, rand(400, 800));
    } else if (!st.stop) {
      note('⚠ 未能无刷新返回列表');
      log('未能无刷新返回列表，停在当前页（未刷新）');
      ui();
    }
  }

  // ── 列表页挑帖 ───────────────────────────────────────────
  // 列表页的未读标记（标题后的蓝点 / 右侧未读数字）与帖子楼层里的 .read-state 是两套完全不同的 DOM，
  // 这里不复用楼层判定，独立识别：未读数字徽章 / 链接 / 类名 + 小尺寸蓝色圆点的视觉兜底。
  function rememberList() {
    if (!/\/t\//.test(location.pathname)) sessionStorage.setItem(NS + 'listUrl', location.href);
  }
  function topicKey(row, link) {
    const id = row.getAttribute('data-topic-id');
    if (id) return 'id:' + id;
    try {
      const parts = new URL(link.href, location.origin).pathname.split('/').filter(Boolean);
      if (parts[0] === 't' && parts.length >= 3) return '/t/' + parts[1] + '/' + parts[2]; // 去掉楼层号
    } catch (e) {}
    return link.href;
  }
  function parseCount(s) {
    const m = String(s == null ? '' : s).match(/(\d[\d,]*)/);
    return m ? (parseInt(m[1].replace(/,/g, ''), 10) || 0) : 0;
  }
  function isVisibleEl(el) {
    if (!el) return false;
    try {
      const cs = getComputedStyle(el);
      if (cs.display === 'none' || cs.visibility === 'hidden' || parseFloat(cs.opacity) === 0) return false;
      const r = el.getBoundingClientRect();
      return r.width > 0 && r.height > 0;
    } catch (e) { return false; }
  }
  function isBlueColor(c) {
    const m = String(c || '').match(/rgba?\(\s*(\d+)[,\s]+(\d+)[,\s]+(\d+)(?:[,\s/]+([\d.]+))?/);
    if (!m) return false;
    const r = +m[1], g = +m[2], b = +m[3], a = m[4] === undefined ? 1 : parseFloat(m[4]);
    if (!(a > 0.2)) return false;
    return b >= 140 && b > r + 40 && b >= g - 10;
  }
  // 视觉兜底：在标题区域里找"小蓝点"（很小、几乎没文字、背景/文字/伪元素是蓝色）
  function hasBlueDot(scope) {
    if (!scope) return false;
    const nodes = scope.querySelectorAll('*');
    const limit = Math.min(nodes.length, 140);
    for (let i = 0; i < limit; i++) {
      const el = nodes[i];
      const tag = String(el.tagName || '').toUpperCase();
      if (tag === 'IMG' || tag === 'SVG') continue;
      const r = el.getBoundingClientRect();
      if (r.width < 3 || r.height < 3) continue;
      if (Math.max(r.width, r.height) > 16) continue;          // 蓝点很小
      if (Math.abs(r.width - r.height) > 5) continue;           // 近似方/圆
      if (String(el.textContent || '').trim().length > 2) continue; // 带文字的多半是分类标签，不算
      try {
        const cs = getComputedStyle(el);
        if (isBlueColor(cs.backgroundColor)) return true;
        if (isBlueColor(cs.color)) return true;
        for (const pe of ['::before', '::after']) {
          const p = getComputedStyle(el, pe);
          if (!p || !p.content || p.content === 'none' || p.content === 'normal') continue;
          if (isBlueColor(p.backgroundColor) || isBlueColor(p.color)) return true;
        }
      } catch (e) { /* ignore */ }
    }
    return false;
  }
  // 单行未读识别 → { unread, num, why }
  function listUnreadInfo(row, link) {
    let num = 0, why = '';
    // 1) 未读数量：a.unread-posts / 徽章 / 指向 /unread 的链接
    const numSels = 'a.unread-posts, .unread-posts, a[href*="/unread"], .badge-notification, .new-posts, .unread-count, .topic-list-data .badge';
    for (const el of row.querySelectorAll(numSels)) {
      if (el.closest('.posters, .topic-list-data.posters, .topic-category, .badge-category__wrapper')) continue;
      if (!isVisibleEl(el)) continue;
      let n = parseCount(el.textContent);
      if (!n) n = parseCount(el.getAttribute('title'));
      if (!n) n = parseCount(el.getAttribute('aria-label'));
      if (n > num) { num = n; why = 'num'; }
      else if (!why && el.matches('a.unread-posts, .unread-posts, a[href*="/unread"], .badge-notification, .new-posts')) why = 'unread-el';
    }
    // 2) 类名/状态标记（标题后面常见的未读/新话题标记）
    const titleCell = link.closest('td.main-link, .main-link, td, .topic-list-data') || row;
    const classText = String(row.className || '') + ' ' +
      Array.from(titleCell.querySelectorAll('[class]')).map(e => typeof e.className === 'string' ? e.className : '').join(' ');
    if (/\b(unseen-topic|unread|unread-posts|new-topic|new-posts|topic-unread)\b/i.test(classText) && !why) why = 'class';
    // 3) 视觉兜底：标题后面/旁边有个小蓝点（class 换了名字也能认出来）
    if (!why && hasBlueDot(titleCell)) why = 'dot';
    return { unread: !!why, num, why };
  }
  function pickBest() {
    if (!isListPage()) return null;   // 帖子页底部的推荐列表不参与挑帖
    const rows = Array.from(document.querySelectorAll('tr.topic-list-item, tr[id^="topic_"], .topic-list-item, tbody tr'));
    const seen = new Set(), cands = [];
    for (const row of rows) {
      const link = row.querySelector('.topic-title a[href*="/t/"], a.title[href*="/t/"], a.raw-link[href*="/t/"]') ||
                   row.querySelector('a[href^="/t/"]') || row.querySelector('a.topic-link');
      if (!link) continue;
      const key = topicKey(row, link);
      if (seen.has(key) || sessionStorage.getItem(NS + 'visited_' + key) === '1') continue;
      const info = listUnreadInfo(row, link);
      if (!info.unread) continue;
      seen.add(key);
      cands.push({ row, link, num: info.num, why: info.why, key });
    }
    if (!cands.length) return null;
    cands.sort((a, b) => b.num - a.num);    // 右侧蓝色未读数字大的优先
    return cands[0];
  }
  async function findPick() {
    if (!isListPage()) return null;
    const countRows = () => document.querySelectorAll('tr.topic-list-item, .topic-list-item, tbody tr').length;
    for (let w = 0; w < 10 && !st.stop; w++) {
      if (!isListPage()) return null;
      if (countRows() > 0) break;
      await wait(rand(400, 700));
    }
    let pick = pickBest();
    if (pick) return pick;
    let rounds = 0, noGrow = 0;
    while (!pick && rounds++ < 8 && !st.stop) {
      if (!isListPage()) break;
      note('列表向下加载更多… ' + rounds + '/8'); ui();
      const before = countRows();
      const grew = await bottomLoadMore(countRows, 3000);
      if (st.stop) break;
      pick = pickBest();
      if (pick) break;
      // 有些列表页是“加载更多”按钮而不是无限滚动
      const more = document.querySelector('button.load-more, .load-more__button, #load-more, a.load-more');
      if (!grew && more && more.offsetParent !== null) { try { more.click(); await wait(rand(900, 1400)); } catch (e) {} }
      pick = pickBest();
      if (pick) break;
      if (countRows() > before) noGrow = 0; else if (++noGrow >= 2) break;
    }
    return pick;   // null = 确实滚到底且没有未读话题
  }

  // ── 流程编排 ─────────────────────────────────────────────
  let busy = false, loopBusy = false, lastPath = '';

  async function run() {
    if (busy) return;
    if (!isTopicPage()) { log('当前不在帖子页，无法开始阅读'); ui(); return; }
    busy = true;
    lastPath = location.pathname;
    st.stop = false; st.running = true; st.paused = false;
    st.readCount = st.dotConfirmed = st.guessCount = 0;
    st.stuckNums = [];
    st.rateHits = 0; st.coolUntil = 0;
    bump('topics', 1);
    let finished = false;
    try { finished = (await readTopic()) === true; }
    catch (e) { if (e !== STOP) console.error('[拟人阅读] 异常', e); }
    finally { st.running = false; ui(); }

    if (finished && CFG.autoLoop && sessionStorage.getItem(NS + 'loop') === '1'
        && daily.topics < 120 && daily.posts < 2500) {
      const backTo = sessionStorage.getItem(NS + 'listUrl') || 'https://linux.do/latest';
      log('本篇读完 ✅ 返回列表…');
      busy = false;
      await wait(rand(600, 1200));
      await goList(backTo);   // 走站内 SPA 路由回列表，不整页刷新
    } else {
      busy = false;
      if (!finished) log('已中止或暂停，停在当前页');
      else { sessionStorage.removeItem(NS + 'loop'); log('循环结束'); }
    }
  }

  async function tryLoop() {
    if (loopBusy || busy) return;
    loopBusy = true;
    try {
      rememberList();
      if (sessionStorage.getItem(NS + 'loop') !== '1') return;
      if (daily.topics >= 120 || daily.posts >= 2500) {
        sessionStorage.removeItem(NS + 'loop'); log('已达每日上限'); return;
      }
      // 挑帖、滚列表只允许在列表页做；帖子页（含底部推荐列表）一律跳过
      if (!isListPage()) { log('当前不是列表页，跳过挑帖'); return; }
      st.pageMode = 'list';
      const pick = await findPick();
      if (st.stop) return;
      if (pick) {
        sessionStorage.setItem(NS + 'visited_' + pick.key, '1');
        log('点击进入话题 · 未读 ' + (pick.num || '新') + (pick.why ? ' [' + pick.why + ']' : '') + '…');
        await wait(rand(500, 1000));
        const ok = await navigateTo(pick.link.href, pick.link);
        if (st.stop) return;
        if (ok || isTopicPage()) {
          lastPath = location.pathname;
          log('已进入话题（无刷新），开始逐层阅读…');
          // 先释放 loopBusy 再启动阅读，避免路由处理器被锁挡住
          loopBusy = false;
          setTimeout(() => {
            if (st.stop || busy || st.running) return;
            waitPosts(() => run());
          }, rand(300, 600));
          return;
        }
        note('⚠ 未能无刷新进入话题');
        log('未能无刷新进入话题，停在列表页（未刷新）。点“开始”重试');
        ui();
        return;
      } else if (!/\/unseen$/.test(location.pathname)) {
        log('本列表暂无未读，切到 /unseen（无刷新）…');
        await wait(rand(700, 1200));
        const ok = await navigateTo('https://linux.do/unseen', null);
        if (st.stop) return;
        if (ok) {
          lastPath = location.pathname;
          loopBusy = false;
          setTimeout(() => { if (!st.stop && !busy && !loopBusy) tryLoop(); }, rand(500, 900));
          return;
        }
        note('⚠ 未能无刷新切换 /unseen');
        log('未能无刷新切换未读列表，停在当前页（未刷新）');
        ui();
        return;
      } else {
        sessionStorage.removeItem(NS + 'loop');
        log('未读列表已读完，循环结束 ✅');
        ui();
      }
    } finally { loopBusy = false; st.pageMode = ''; }
  }

  function stop() {
    st.stop = true; st.running = false; st.paused = false; st.pageMode = '';
    sessionStorage.removeItem(NS + 'loop');
    try { Object.keys(sessionStorage).filter(k => k.indexOf(NS + 'visited_') === 0).forEach(k => sessionStorage.removeItem(k)); } catch (e) {}
    note('已停止'); log('已停止'); ui();
  }

  // 按当前页面类型分流启动：帖子页=阅读，列表页=挑帖，其他页不启动
  function startFromCurrentPage() {
    const kind = pageKind();
    if (kind === 'topic') { run(); return true; }
    if (kind === 'list') { tryLoop(); return true; }
    log('当前页面不是列表或帖子页，无法开始');
    ui();
    return false;
  }

  // SPA 路由钩子：进入帖子页开读，回到列表页挑帖；同一路径只处理一次
  function waitPosts(cb) {
    (async () => {
      for (let i = 0; i < 20 && !st.stop && isTopicPage() && collectPosts().length === 0; i++) await wait(400);
      if (!st.stop && isTopicPage() && collectPosts().length > 0) cb();
    })();
  }
  function onRoute() {
    setTimeout(() => {
      if (busy || loopBusy || st.stop) return;
      if (sessionStorage.getItem(NS + 'loop') !== '1') return;
      const p = location.pathname;
      if (p === lastPath) return;
      lastPath = p;
      const kind = pageKind();
      if (kind === 'topic') { log('进入帖子页，开始逐层阅读…'); waitPosts(() => run()); }
      else if (kind === 'list') { tryLoop(); }
      // 其他页面（用户中心/设置/搜索等）：页面类型不匹配，什么都不做
    }, rand(800, 1400));
  }
  try {
    const H = PW.history || history;
    ['pushState', 'replaceState'].forEach(fn => {
      const orig = H[fn];
      H[fn] = function () { const r = orig.apply(this, arguments); onRoute(); return r; };
    });
  } catch (e) { console.warn('[拟人阅读] 路由钩子挂载失败', e); }
  try { (PW.addEventListener ? PW : window).addEventListener('popstate', onRoute); } catch (e) { /* ignore */ }

  // ── 面板 UI ──────────────────────────────────────────────
  let panel, body, logEl, settingsEl;
  function buildUI() {
    panel = document.createElement('div');
    panel.id = 'lhr2-panel';
    panel.style.cssText = [
      'position:fixed', 'right:16px', 'bottom:16px', 'z-index:2147483647',
      'width:250px', 'font:13px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif',
      'background:rgba(22,24,28,.94)', 'color:#e8eaed', 'border:1px solid #3c4043',
      'border-radius:12px', 'box-shadow:0 8px 28px rgba(0,0,0,.45)', 'user-select:none',
    ].join(';');
    const head = document.createElement('div');
    head.style.cssText = 'padding:9px 12px;display:flex;align-items:center;cursor:pointer;border-bottom:1px solid #30343a';
    head.innerHTML = '<b style="flex:1">🤖 拟人阅读 v2.6 自动更新版</b><span id="lhr2-fold" style="opacity:.7">▾</span>';
    head.onclick = () => {
      const hide = body.style.display !== 'none';
      body.style.display = hide ? 'none' : 'block';
      document.getElementById('lhr2-fold').textContent = hide ? '▸' : '▾';
    };
    panel.appendChild(head);
    body = document.createElement('div');
    body.style.cssText = 'padding:10px 12px';
    body.innerHTML = [
      '<div id="lhr2-status" style="margin-bottom:6px"></div>',
      '<div style="height:6px;background:#30343a;border-radius:4px;overflow:hidden;margin-bottom:8px"><div id="lhr2-bar" style="height:100%;width:0;background:#4c9aff;transition:width .3s"></div></div>',
      '<div id="lhr2-log" style="font-size:12px;opacity:.75;min-height:18px;margin-bottom:8px"></div>',
      '<div style="display:flex;gap:6px;flex-wrap:wrap">',
      '  <button id="lhr2-run" style="flex:1;min-width:70px">开始</button>',
      '  <button id="lhr2-stop" style="flex:1;min-width:70px">停止</button>',
      '  <button id="lhr2-set" style="flex:1;min-width:70px">设置</button>',
      '</div>',
      '<div id="lhr2-settings" style="display:none;margin-top:10px;border-top:1px solid #30343a;padding-top:8px"></div>',
      '<div style="font-size:11px;opacity:.5;margin-top:8px">真实滚动上报 · 不伪造请求 · 仍有封号风险，请保守使用</div>',
    ].join('');
    panel.appendChild(body);
    document.body.appendChild(panel);
    body.querySelectorAll('button').forEach(b => { b.style.cssText = 'background:#3a3f46;color:#e8eaed;border:0;border-radius:6px;padding:6px 8px;cursor:pointer;font-size:12px'; });
    body.querySelector('#lhr2-run').onclick = () => {
      if (busy || st.running) return;
      if (pageKind() === 'other') { log('当前页面不是列表或帖子页，无法开始'); ui(); return; }
      sessionStorage.setItem(NS + 'loop', '1');
      startFromCurrentPage();
    };
    body.querySelector('#lhr2-stop').onclick = stop;
    body.querySelector('#lhr2-set').onclick = () => {
      const box = document.getElementById('lhr2-settings');
      box.style.display = box.style.display === 'none' ? 'block' : 'none';
      if (box.style.display === 'block') renderSettings(box);
    };
    logEl = body.querySelector('#lhr2-log');
    settingsEl = body.querySelector('#lhr2-settings');
    ui();
  }
  function renderSettings(box) {
    const fields = [
      ['stepMin', '滚动最小步长(px)', 'number'],
      ['stepMax', '滚动最大步长(px)', 'number'],
      ['batchMin', '每批最少层数', 'number'],
      ['batchMax', '每批最多层数', 'number'],
      ['screenFill', '整批占屏比例(0.4~0.9)', 'number'],
      ['minDwell', '最短停留(ms)', 'number'],
      ['maxDwell', '最长停留(ms)', 'number'],
      ['dotWait', '蓝点观察时长(ms)', 'number'],
      ['requireDotGone', '蓝点不变色就停下', 'checkbox'],
      ['stuckRetries', '429时重试本批轮数', 'number'],
      ['cooldown', '429冷却基准(ms)', 'number'],
      ['autoLoop', '双层循环(列表↔帖子)', 'checkbox'],
    ];
    box.innerHTML = fields.map(([k, label, type]) => {
      const v = CFG[k];
      if (type === 'checkbox') return '<label style="display:flex;justify-content:space-between;align-items:center;margin:4px 0"><span>' + label + '</span><input type="checkbox" data-k="' + k + '"' + (v ? ' checked' : '') + '></label>';
      return '<label style="display:flex;justify-content:space-between;align-items:center;margin:4px 0"><span>' + label + '</span><input type="number" data-k="' + k + '" value="' + v + '" style="width:88px;background:#2b2f35;color:#e8eaed;border:1px solid #3c4043;border-radius:4px;padding:2px 5px"></label>';
    }).join('') + '<button id="lhr2-save" style="width:100%;margin-top:6px;background:#4c9aff;color:#fff;border:0;border-radius:6px;padding:6px;cursor:pointer;font-size:12px">保存设置</button>';
    box.querySelector('#lhr2-save').onclick = () => {
      box.querySelectorAll('[data-k]').forEach(inp => {
        const k = inp.dataset.k;
        CFG[k] = inp.type === 'checkbox' ? inp.checked : Number(inp.value);
      });
      if (CFG.maxDwell < CFG.minDwell) CFG.maxDwell = CFG.minDwell;
      saveCfg(); log('设置已保存'); ui();
    };
  }
  function note(t) { st.note = t; }
  function log(t) { if (logEl) logEl.textContent = t; }
  function ui() {
    if (!panel) return;
    const status = document.getElementById('lhr2-status');
    if (!status) return;
    const mode = st.running ? '阅读中…' : (st.paused ? '⏸ 已暂停' : (st.note && st.note.indexOf('停止') >= 0 ? '已停止' : '待机'));
    status.innerHTML = '<b>' + mode + '</b> · 楼层 ' + (st.stuckNums.length ? st.stuckNums.join(',') : (st.nextNum || 0)) + '/' + (st.total || 0)
      + ' · 已读 ' + st.readCount
      + (st.dotConfirmed ? ' · 蓝点确认 ' + st.dotConfirmed : '')
      + (st.guessCount ? ' · 推测 ' + st.guessCount : '')
      + (st.note ? '<br><span style="color:#ffb74d">' + st.note + '</span>' : '');
    const bar = document.getElementById('lhr2-bar');
    if (bar) bar.style.width = (st.total ? Math.max(0, Math.min(100, st.nextNum / st.total * 100)) : 0) + '%';
    const runBtn = document.getElementById('lhr2-run');
    if (runBtn) runBtn.textContent = st.running ? '运行中' : '开始';
  }
  setInterval(() => { if (st.running || st.coolUntil) { if (st.coolUntil) note('⏳ 429 冷却 ' + Math.max(0, Math.ceil((st.coolUntil - Date.now()) / 1000)) + 's'); ui(); } }, 1000);

  GM_registerMenuCommand('▶ 开始/继续（逐层慢读）', () => {
    if (busy || st.running) return;
    if (pageKind() === 'other') { log('当前页面不是列表或帖子页，无法开始'); ui(); return; }
    sessionStorage.setItem(NS + 'loop', '1');
    startFromCurrentPage();
  });
  GM_registerMenuCommand('⏹ 停止', stop);
  GM_registerMenuCommand('🔍 诊断列表未读识别', () => {
    const rows = Array.from(document.querySelectorAll('tr.topic-list-item, tr[id^="topic_"], .topic-list-item, tbody tr'));
    const out = [], seen = new Set();
    for (const row of rows) {
      const link = row.querySelector('.topic-title a[href*="/t/"], a.title[href*="/t/"], a.raw-link[href*="/t/"]') ||
                   row.querySelector('a[href^="/t/"]') || row.querySelector('a.topic-link');
      if (!link) continue;
      const key = topicKey(row, link);
      if (seen.has(key)) continue;
      seen.add(key);
      const info = listUnreadInfo(row, link);
      out.push({
        标题: String(link.textContent || '').trim().slice(0, 24),
        未读: info.unread,
        数量: info.num,
        依据: info.why || '-',
        行类名: String(row.className || '').replace(/\s+/g, ' ').slice(0, 60),
      });
    }
    console.table(out);
    log('列表诊断：' + out.length + ' 行，未读 ' + out.filter(x => x.未读).length + ' 个（见控制台）');
  });
  GM_registerMenuCommand('🔍 诊断蓝点识别', () => {
    const posts = collectPosts();
    if (!posts.length) { log('诊断：没找到楼层'); return; }
    const rows = posts.slice(0, 12).map(p => {
      const rs = resolveDot(p.el);
      return {
        楼层: p.num,
        未读: isUnread(p.el),
        有标记: !!rs,
        类名: rs ? String(rs.className) : '(无 .read-state)',
        HTML: rs ? String(rs.outerHTML).replace(/\s+/g, ' ').slice(0, 80) : '-',
      };
    });
    console.table(rows);
    log('诊断：共 ' + posts.length + ' 层，未读 ' + posts.filter(p => isUnread(p.el)).length + ' 个（见控制台）');
  });

  function init() {
    buildUI();
    lastPath = location.pathname;
    const kind = pageKind();
    rememberList();
    if (kind === 'topic') {
      if (sessionStorage.getItem(NS + 'loop') === '1') {
        log('帖子页 · 自动接续，逐层阅读…');
        setTimeout(() => waitPosts(() => run()), rand(900, 1500));
      } else log('帖子页 · 点"开始"逐层阅读');
    } else if (kind === 'list') {
      if (sessionStorage.getItem(NS + 'loop') === '1') tryLoop();
      else log('列表页 · 点"开始"进入自动循环');
    } else {
      log('其他页面 · 仅支持列表页/帖子页');
    }
  }
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', init);
  else init();
})();
