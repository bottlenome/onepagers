// 自動の遊び手(ブラウザの中で動く)。本物の画面と、本物のキー入力の道を通って物語を進める。
// 段が変わって静かになるたびに、画に残っているもの・部品の数・おかしな字を調べて log に書く。test/play.mjs が流しこむ。
window.__bot = (() => {
  const X = window.__LC, { g, ui, D, R } = X; X.live = false; const ch = new MessageChannel(), q = []; ch.port1.onmessage = () => q.shift()?.();
  const yieldNow = () => new Promise(r => { q.push(r); ch.port2.postMessage(0); }), real = ms => new Promise(r => setTimeout(r, ms)), log = [], opt = { touch: false };
  const tick = async (n = 1) => { for (let i = 0; i < n; i += 3) { X.step(Math.min(3, n - i), 1 / 30, 0); await yieldNow(); } };
  const ev = (t, c) => window.dispatchEvent(new KeyboardEvent(t, { code: c, key: c, bubbles: true, cancelable: true })), press = async (c, n = 2) => { ev('keydown', c); await tick(n); ev('keyup', c); await tick(1); };
  const vis = e => { let o = 1; for (let x = e; x && x !== document.documentElement; x = x.parentElement) { const c = getComputedStyle(x); if (c.display === 'none' || c.visibility === 'hidden') return false; o *= +c.opacity; } if (o < .05) return false; const r = e.getBoundingClientRect(); return r.width > 2 && r.height > 2 && r.right > 0 && r.bottom > 0 && r.left < innerWidth && r.top < innerHeight; };
  // いま見えている部品の一覧
  const seenParts = () => { const o = {}, add = (p, e) => { if (vis(e)) { const k = p + (e.className?.baseVal ?? e.className ?? e.tagName); o[k] = (o[k] || 0) + 1; } }; for (const e of ui.root.children) add('/', e); for (const e of document.querySelector('.hud')?.children || []) add('hud/', e); for (const e of document.querySelectorAll('.w > *')) add('w/', e); return o; };
  // 段に見合う強さと持ち物(育てる手間をはぶく)
  const GEAR = [[1, 'wooden_stick', 'cloth'], [4, 'copper_sword', 'leather'], [9, 'iron_sword', 'chainmail'], [18, 'steel_sword', 'iron_armor'], [25, 'mithril_sword', 'mithril_armor']];
  // 道順: 決戦が周回を求めるので、段に合わせてめぐっておく。関守には魔法、竜から先は騎士
  const path = () => { const p = D.st.p, s = D.step, up = n => { while (p.lv < n) R.levelUp(p, () => .5); }, go = (job, adv, n) => { up(16); if (p.job !== job) R.changeJob(p, job, true); if (adv) { up(15); R.changeJob(p, adv); } up(n); }; if (s.id === 'c3_gate' && p.loops < 1) { if (p.job === 'mage') return; go('mage', null, 16); } else if (s.ch >= 3 && s.id !== 'c3_gate') { if (p.loops < 1) go(p.job === 'mage' ? 'priest' : 'mage', null, 20); if (p.loops < 2 && (s.id === 'c3_dragon' || s.ch > 3)) go('warrior', 'knight', 26); if (p.loops < 3 && s.ch >= 5) { go('priest', 'paladin', 28); go('warrior', 'knight', 28); } } };
  const level = lv => { const p = D.st.p; path(); while (p.lv < lv) R.levelUp(p, () => .5); const T = { staff: [['wooden_staff', 'robe'], ['magic_staff', 'magic_robe']] }[['mage', 'archmage', 'priest', 'sage'].includes(p.job) ? 'staff' : ''], G = T ? [0, ...T[lv >= 9 ? 1 : 0]] : GEAR.filter(e => lv >= e[0]).at(-1); p.eq.weapon = R.newEquip(G[1]); p.eq.armor = R.newEquip(G[2]); p.items.hi_herb = 8; p.items.herb = 8; p.items.magic_water = 5; g.hero.refresh(); g.hero.hp = g.hero.maxHp; g.hero.mp = g.hero.maxMp; for (const a of g.allies) { a.level(g.allyLv()); a.hp = a.maxHp; } };
  const seen = new Set(), bad = new Set(), shots = [], INNER = ['mine', 'throne', 'oldcastle', 'deep', 'tower']; let last = '', made = false, keys = 0, since = performance.now(); const odd = (id, ...t) => log.push({ id, odd: t });
  const kits = new Set(g.eng.renderer.info.programs.map(p => p.cacheKey));   // はじめにそろえた、描く仕掛け
  // 静かなときの点検。まだ何かが動いていれば false(あとでもう一度)
  const quiet = async id => {
    await tick(40); await real(900); await tick(60); if (opt.touch) { g.input.set('touch'); await tick(6); await real(200); } if (D.busy || D.S.on || ui.wants() || g.inBattle) return false; X.step(1, 1 / 30, 1); await yieldNow();
    const o = [], live = L => (L || []).filter(x => !x.free && !(x.k === 4)).length, fx = [live(g.fxs.G), live(g.fxs.S), live(g.fxs.B), g.dangers.length], side = [document.scrollingElement, document.body, ui.root, ...ui.root.querySelectorAll('*')].filter(e => e?.scrollLeft > 0 && vis(e));
    if (fx.some(n => n)) o.push(`消え残り(地面${fx[0]} 立体${fx[1]} 稲妻${fx[2]} 予告${fx[3]})`); const lost = g.party.filter(a => a !== g.hero && !a.down && Math.hypot(a.pos.x - g.hero.pos.x, a.pos.z - g.hero.pos.z) > 5); if (lost.length) o.push('仲間がそばにいない ' + lost.map(a => a.name + Math.round(Math.hypot(a.pos.x - g.hero.pos.x, a.pos.z - g.hero.pos.z)) + 'm')); if (side.length) o.push('横にずれた部品 ' + side.map(e => e.id || e.className || e.tagName).slice(0, 4));
    if (g.cam.shot) o.push('カメラが場面のまま'); if (g.frozen) o.push('時が止まったまま'); if (g.noAggro) o.push('魔物が気づかないまま'); if (g.slowT > 0) o.push('時がゆるんだまま'); if (ui.layers.L.length) o.push('開いたままの頁 ' + ui.layers.L.length); if (D.S.extra.size) o.push('場面の役者が残る ' + D.S.extra.size); if (g.hero.scripted) o.push('主人公が台本のまま'); if (g.eng.pipe.p.dof.x > .02) o.push('ぼけが残る'); for (const a of g.party) if (a.body.group.visible === false) o.push('見えない味方 ' + a.name);
    for (const { cacheKey: k } of g.eng.renderer.info.programs) if (!kits.has(k)) { kits.add(k); o.push('描く仕掛けが、遊びの途中で作られた(src/gfx/warm.js に見本を足す) ' + k.slice(0, 60)); }
    const m = g.eng.renderer.info.memory; log.push({ id, parts: seenParts(), dom: document.querySelectorAll('*').length, geo: m.geometries, tex: m.textures, heap: Math.round((performance.memory?.usedJSHeapSize || 0) / 1e6), odd: o }); shots.push(id); return true;
  };
  // メニューの頁をひとめぐりして、閉じる
  const tour = async () => { const id = D.st.step; await press('Tab', 6); if (!ui.menu) return odd(id, 'メニューが開かない'); for (let i = 0; i < 7; i++) { await tick(4); const no = [...document.querySelectorAll('.log-l p')].filter(e => getComputedStyle(e).display === 'none').length; if (no) odd(id, `会話の記録に、見えない行が ${no}`); await press('ArrowDown', 2); await press('KeyR', 4); } await press('Escape', 6); await real(300); await tick(6); if (ui.menu || ui.wants()) odd(id, 'メニューが閉じない'); };
  const face = (n, d = 1.3) => g.hero.place(n.pos.x + Math.sin(n.yaw) * d, n.pos.z + Math.cos(n.yaw) * d, n.yaw + Math.PI, n.pos.y);
  // せりふの枠は、いつも画面の中に、読める幅で出ているか
  const boxed = id => { const T = ui.talk; if (!T.on || !T.cur || !vis(T.box)) return; const r = T.box.getBoundingClientRect(); if ((r.left < -2 || r.right > innerWidth + 2 || r.bottom > innerHeight + 2 || r.width < Math.min(300, innerWidth * .7)) && !bad.has('枠' + id)) { bad.add('枠' + id); odd(id, `せりふの枠が画面からはみ出す(左 ${Math.round(r.left)} 右 ${Math.round(r.right)} 下 ${Math.round(r.bottom)})`); } };
  // 町にいる人ひとりに話しかけて、立ち話を終える(ひとつの町で一度)
  const met = new Set(), chat = async id => {
    const h = g.hero, n = [...D.npc.values()].filter(n => !n.def?.fac && n.key !== D.step.talk && Math.hypot(n.pos.x - h.pos.x, n.pos.z - h.pos.z) < 60 && D.lines(n).length).sort((a, b) => Math.hypot(a.pos.x - h.pos.x, a.pos.z - h.pos.z) - Math.hypot(b.pos.x - h.pos.x, b.pos.z - h.pos.z))[0], town = D.loc?.town || D.loc?.site; if (!n || !town || met.has(town)) return; met.add(town);
    const back = [h.pos.x, h.pos.z, h.yaw, h.pos.y]; face(n); await until(() => D.focus?.npc === n, 40); if (D.focus?.npc === n) { await press('KeyE', 3); await until(() => ui.talk.cur, 60); await real(700); await tick(6); if (!ui.talk.cur) odd(id, '話しかけても、せりふが出ない ' + n.key); boxed(id); }
    for (let i = 0; i < 80 && (D.S.on || D.busy || ui.wants()); i++) { boxed(id); await press('Enter', 3); await tick(6); } h.place(...back);
  };
  let pathed = '', lost = 0, at = ''; const fight = async id => { const h = g.hero, lv = D.step.lv || 30, dn = D.st.stats.down; if (at !== id) { at = id; lost = dn; }   // 負けるたびに、手ごころを強める
    if (id !== 'c0' && (h.p.lv < lv || pathed !== id)) { pathed = id; level(lv); } g.cheat = { dmg: (id === 'c0' ? 3 : 5) * (1 + (dn - lost) * .5), def: .15 / (1 + (dn - lost) * .5) }; const k = ['KeyJ', 'KeyJ', 'KeyJ', 'KeyJ', 'KeyK', 'KeyL', 'KeyQ', 'KeyR', 'KeyH', 'Space', 'Digit1', 'Digit2', 'Digit3', 'Digit4'][Math.random() * 14 | 0]; if (!h.auto_ && !g.noAuto && Math.random() < .1) await press('KeyT'); await press(k, 3); await tick(9); };
  // たおせ、の段: 目印へ行き、そこに本当に出てきた相手とだけ戦う(こちらで魔物を出してしまうと、出ない不具合に気づけない)
  const hunt = async (s, id) => {
    const h = g.hero, L = () => g.foes.filter(f => !f.dead && !f.gone); if (Math.hypot(h.pos.x - s.at[0], h.pos.z - s.at[1]) > 40) h.place(s.at[0] - 12, s.at[1] - 6, 1); await until(() => { const T = D.target(); return L().some(f => Math.hypot(f.pos.x - T.x, f.pos.z - T.z) < 1.5); }, 160);
    const T = D.target(), f = L().sort((a, b) => Math.hypot(a.pos.x - T.x, a.pos.z - T.z) - Math.hypot(b.pos.x - T.x, b.pos.z - T.z))[0], d = f ? h.dist(f) : 99; if (d > 40) { if (!bad.has('的' + id)) { bad.add('的' + id); odd(id, `目印に来ても、魔物がいない(いちばん近くて ${Math.round(d)}m)`); } await tick(60); return; }
    h.place(f.pos.x + 1.8, f.pos.z, -Math.PI / 2); await tick(3); await press('KeyL'); g.cheat = { dmg: 5, def: .2 }; for (let k = 0; k < 60 && !f.dead; k++) await press('KeyJ', 4); await tick(20); g.cheat = null; if (D.st.flags.hunt >= s.kill) await tick(80);
  };
  const until = async (f, n = 600) => { for (let i = 0; i < n && !f(); i++) { await tick(3); await real(5); } return f(); };
  // 主人公を作る頁: 名を書いて、決める
  const create = async () => { made = true; await tick(30); const i = document.querySelector('.create input, .cre input, input'); if (i) { i.value = 'ミナト'; for (const t of ['input', 'change']) i.dispatchEvent(new Event(t, { bubbles: true })); } await tick(6); [...document.querySelectorAll('button, .btn')].find(e => /これで書く/.test(e.innerText))?.click(); await tick(10); };
  // ms だけ進める。撮ってほしいときは { shot }、着いたら { done }、行きづまったら { stuck }
  async function go(ms, to = 'end') {
    const end = performance.now() + ms; while (performance.now() < end) {
      const st = D.st, id = st.step, s = D.step; if (id !== last) { last = id; since = performance.now(); log.push({ step: id, t: Math.round(g.time), keys }); } if (shots.length) return { shot: shots.shift() };
      const t = ui.root.textContent.match(/.{0,14}(null|undefined|NaN|\[object).{0,14}/); if (t && !bad.has(t[1] + id)) { bad.add(t[1] + id); odd(id, 'おかしな字: ' + t[0]); }
      if ((id === to || id === 'end') && !D.busy && !D.S.on && !D.moving && !ui.wants()) { if (seen.has(id)) return { done: id }; if (await quiet(id)) seen.add(id); continue; }
      if (performance.now() - since > (id === 'c7_end' ? 5e5 : 1.5e5)) { odd(id, '進まない'); return { stuck: id }; }   // 結末は、つくった人たちの名が流れるあいだ、本当の時間がかかる
      if (!made && document.querySelector('.jobs .sel')) { await create(); continue; }
      if (ui.wants()) { keys++; await press('Enter', 3); if (!D.S.on && !D.busy && keys % 40 === 39) await press('Escape', 3); continue; }
      if (D.duel) { await fight(id); continue; } if (D.busy || D.S.on || D.moving) { await tick(9); boxed(id); if (D.S.on) await press('Enter', 1); continue; }
      if (!seen.has(id)) { if (await quiet(id)) { seen.add(id); if (seen.size % 3 === 1) await tour(); await chat(id); } continue; }
      if (s.kill) { await hunt(s, id); continue; } if (s.lv) level(s.lv); g.clearFoes(); if (g.battle.on) g.endBattle(true);
      const inn = s.enter || (typeof s.at?.[0] === 'string' && INNER.includes(s.at[0]) ? s.at[0] : null); if (inn && g.world.innerId !== inn) { D.enter(inn); await until(() => !D.moving && g.world.innerId === inn || D.S.on || D.busy); continue; } if (!inn && g.world.inner) { D.leave(g.world.innerId); await until(() => !D.moving && !g.world.inner); continue; }
      const p = D.S.at(s.at); if (!p) { odd(id, '目的地がない'); return { stuck: id }; }
      if (s.talk) { g.hero.place(p.x + .8, p.z + .8, 0, p.y); D.locate(); await until(() => D.npc.get(s.talk), 200); const n = D.npc.get(s.talk); if (!n) { odd(id, '話し相手がいない ' + s.talk); return { stuck: id }; } face(n); await until(() => D.focus?.npc === n, 40); if (D.focus?.npc === n) await press('KeyE', 3); else { odd(id, '目の前なのに話しかけられない ' + s.talk); D.talk(n); } }
      else { g.hero.place(p.x + (s.press ? .5 : 1), p.z + .5, 0, p.y); for (const a of g.allies) a.place(p.x - 1, p.z - 1, 0, p.y); if (s.press) { await until(() => D.focus?.fn, 40); await press('KeyE', 3); } }
      for (let i = 0; i < 60 && !D.busy && D.st.step === id && !D.S.on; i++) await tick(3);
    } return {};
  }
  return { go, log, opt };
})();
