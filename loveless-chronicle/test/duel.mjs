// お城の闘技場の手ごわさ: 見本の八人を、遊び手の側(オート)と相手の側に立たせて総当たり。同じ人どうしで半々あたり、20〜90秒が目あて
// 使い方: node test/duel.mjs [--n=2] [--me=6,7] [--foe=1,2] [--part=1/4] [--hp=5 --add=900 --base=.5 --k=.36(CHAMP の値をためす) --blow=.65] [--v]
import { writeSync } from 'node:fs'; import { format } from 'node:util';
for (const k of ['log', 'warn', 'error']) console[k] = (...a) => writeSync(1, format(...a) + '\n');
const { FakeEngine, ROOT } = await import('./lib/headless.mjs'), { fakeUI } = await import('./lib/stub.mjs'), A = process.argv.slice(2), opt = (k, d) => A.find(a => a.startsWith(`--${k}=`))?.slice(k.length + 3) ?? d, V = A.includes('--v'), N = +opt('n', 2), [pi, pn] = opt('part', '1/1').split('/').map(Number), pickL = k => opt(k, '1,2,3,4,5,6,7,8').split(',').map(v => v - 1);
const { Game } = await import('../src/game/game.js'), { lib } = await import('../src/anim/person.js'), { Director } = await import('../src/story/director.js'), R = await import('../src/game/rules.js'), ST = await import('../src/game/state.js'), G = await import('../src/data/guests.js'), { CHAMP } = await import('../src/game/champ.js'); for (const k in CHAMP) if (opt(k) !== undefined) CHAMP[k] = +opt(k); if (opt('blow')) R.DUEL.k = +opt('blow');
const g = new Game(document.createElement('canvas'), { engine: new FakeEngine() }); g.strict = true; g.sitesMiss = true; await lib.init(ROOT + '/assets/models/'); await g.world.load(ROOT + '/assets/'); const ui = fakeUI(g, 0), D = new Director(g, ui); g.hud = ui; g.input.mode = 'none'; g.input.ctx = 'field'; g.auto = true; process.on('unhandledRejection', e => { console.log('✗', String(e?.stack || e).split('\n').slice(0, 6).join('\n')); process.exit(1); });
const Y = () => new Promise(r => setImmediate(r)), run = async (f, max) => { const t = g.real; let i = 0; while (!f()) { g.tick(1 / 30); if (!(++i % 8)) await Y(); if (g.real - t > max) return false; } return true; };
const st = ST.newState('あかり', 'warrior', undefined, 'normal'); st.step = 'c5_gate'; st.ch = 5; st.party = []; await D.begin(st); await run(() => !D.busy && !D.moving && !D.S.on, 60); await D.put({ xz: [-300, 330], quiet: 1 }); await run(() => !D.moving, 10); D.sp.on = false; D.update = () => {}; g.clearFoes(); g.gainExp = () => {}; g.heroDown = () => {}; const X = g.hero.pos.x, Z = g.hero.pos.z;
const P = G.people(), S = G.samples(); let q = 0, bad = 0, all = [];
for (const i of pickL('me')) for (const j of pickL('foe')) if (q++ % pn === pi - 1) {
  let win = 0, T = 0, dodge = 0, hurt = 0; for (let k = 0; k < N; k++) {
    g.shots.clear(); g.T.length = 0; g.clearFoes(); g.battle.on && g.endBattle(true); await g.setAllies([]); const p = structuredClone(P[i]); p.items = {}; Object.assign(g.hero.p, p); st.p = g.hero.p; await g.setHero(st.p); const h = g.hero; h.refresh(); h.hp = h.maxHp; h.mp = h.maxMp; h.dead = h.down = false; h.auto_ = true; h.place(X, Z, 0);
    const f = await D.champ(S[j]); g.addFoe(f, X, Z + 9, Math.PI); f.home = { x: X, z: Z + 4 }; const t0 = g.time; await run(() => f.dead || f.gone || h.dead || h.hp <= 0, 240); if (f.dead && h.hp > 0) win++; T += g.time - t0; hurt += Math.max(0, f.hp) / f.maxHp; }
  all.push([i, j, win / N, T / N]); console.log(`${i === j ? '=' : ' '} ${S[i].name} 対 ${S[j].name}  勝${win}/${N} ${(T / N).toFixed(0)}秒 残り${(hurt / N * 100).toFixed(0)}%`);
}
console.log('M ' + JSON.stringify(all)); process.exit(0);
