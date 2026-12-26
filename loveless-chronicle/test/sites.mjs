// 町と内部の検査: 書類(docs/places.md)にある場所の名がすべてあり、立てる所にあり、門から歩いて行けるか。大きさの上限も見る
// 使い方: node test/sites.mjs [町や内部の名…] [--v] [--map=歩ける所の図.pgm(町を一つだけ指定したとき)]
import { writeSync, readFileSync, writeFileSync, statSync, existsSync } from 'node:fs'; import { format } from 'node:util';
for (const k of ['log', 'warn', 'error']) console[k] = (...a) => writeSync(1, format(...a) + '\n');
const { FakeEngine, ROOT } = await import('./lib/headless.mjs'), { World } = await import('../src/world/world.js'), { Interior } = await import('../src/world/site.js');
const A = process.argv.slice(2), V = A.includes('--v'), only = A.filter(a => !a.startsWith('--')), MAP = A.find(a => a.startsWith('--map='))?.slice(6), DIR = ROOT + '/assets/world/sites/', KB = f => existsSync(DIR + f) ? statSync(DIR + f).size / 1024 : 0, DEG = Math.PI / 180;

// ---- 書類から名前を読む ----
const SPEC = {}, doc = readFileSync(ROOT + '/docs/places.md', 'utf8');
function names(text) {      // `a1`〜`a6` は続き番号、「(各 `_c`)」は同じ区切りの全部に _c、`x` `_c` は直前の名に _c
  const out = [], re = /`([^`]+)`/g; let m, last = 0, seg = [], range = false; while ((m = re.exec(text))) {
    const gap = text.slice(last, m.index), t = m[1]; last = re.lastIndex; if (/[/|\n]/.test(gap)) seg = []; range = /^〜$/.test(gap.trim()) || /〜$/.test(gap); const each = /各\s*$/.test(gap);
    if (/^(_c)$/.test(t)) { for (const n of each ? seg.slice() : seg.slice(-1)) out.push(n + '_c'); continue; } if (/^〜?`?_c/.test(t)) continue; if (!/^[a-z][a-z0-9_]*$/.test(t)) continue;
    if (range && seg.length) { const p = seg.at(-1), a = p.match(/^(.*?)(\d+)(_c)?$/), b = t.match(/^(.*?)(\d+)(_c)?$/); if (a && b && a[1] === b[1] && a[3] === b[3]) { for (let i = +a[2] + 1; i <= +b[2]; i++) { const n = a[1] + i + (a[3] || ''); out.push(n); seg.push(n); } continue; } }
    if (range && /^5_c$/.test(t)) continue; out.push(t); seg.push(t);
  } return [...new Set(out)].filter(n => !['flora', 'nav', 'json', 'place', 'lights', 'spots', 'walls'].includes(n));
}
for (const b of doc.split(/\n### /).slice(1)) { const id = b.match(/^[a-z]+\d?/)?.[0]; if (id) SPEC[id] = names(b.slice(b.indexOf('\n')).split(/\n## /)[0]); }
for (const id in SPEC) SPEC[id] = SPEC[id].filter(n => !SPEC[n]);       // ほかの町の名(文の中の言及)は除く
const IN = {}; for (const l of doc.split('\n')) { const m = l.match(/^\| (mine|oldcastle|deep|tower|throne) \|/); if (m) { IN[m[1]] = names(l.split('|')[4]); if (m[1] === 'tower') for (let i = 1; i <= 5; i++) IN.tower.push(`mem${i}_c`); IN[m[1]] = [...new Set(IN[m[1]])]; } }

let bad = 0, warns = 0; const R = [], fail = (s, m) => { bad++; console.log(`  ✗ ${s}: ${m}`); }, warn = (s, m) => { warns++; if (V || m[0] === '!') console.log(`  △ ${s}: ${m}`); };
const SEAT = /^(seat|wait|sit|bench|chair)/, LOOK = /^(egg|toma_table|cradle|nest|tree|bell|ship|spring|perch|anvil|throne|portrait|statue|myrtle|laurel_tree|lighthouse|names|heather|fire|tab\d|wagon\d|barn|mem\d)$/, KEEP = /^(inn|shop_|smith$|synth$|enhance$|bank$|warehouse$|library$|tavern$|guild$|shadow$|job$|mina$)/, ang = d => Math.abs(Math.atan2(Math.sin(d), Math.cos(d)));
const W = new World(new FakeEngine()); await W.load(ROOT + '/assets/'); const S = W.sites, F = W.e.flora, json = S.json;

// ---- 屋外 ----
const CELL = .3, RAD = .45; let MAPID = only[0];
function flood(starts, cx, cz, r) {
  const n = Math.ceil(r * 2 / CELL), seen = new Map(), Q = []; let edge = false; const put = (i, j, y) => { const k = j * n + i, l = seen.get(k); if (l) { if (l.some(q => Math.abs(q - y) < .7)) return; l.push(y); } else seen.set(k, [y]); Q.push(i, j, y); };
  for (const s of starts) put(Math.floor((s.x - cx + r) / CELL), Math.floor((s.z - cz + r) / CELL), s.y);
  for (let q = 0; q < Q.length; q += 3) {
    const i = Q[q], j = Q[q + 1], y = Q[q + 2]; for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const I = i + a, J = j + b, x = cx - r + (I + .5) * CELL, z = cz - r + (J + .5) * CELL, d = Math.hypot(x - cx, z - cz); if (d > r - 1) { edge = true; continue; } const l = seen.get(J * n + I); if (l && l.some(v => Math.abs(v - y) < .5)) continue;
      const f = W.floor(x, z, y + .1); if (f - y > .5 || y - f > .95 || W.water(x, z) - f > 1.1) continue; const p = { x, y: f, z }; if (S.collide(p, RAD)) continue; let h = false; F.collide(x, z, RAD, f, () => { h = true; }); if (h) continue; put(I, J, f);
    }
  }
  if (MAP) { const b = new Uint8Array(n * n); for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) { const x = cx - r + (i + .5) * CELL, z = cz - r + (j + .5) * CELL, f = W.floor(x, z, 1e4), w = W.water(x, z) - f > 1.1; b[j * n + i] = seen.has(j * n + i) ? 235 : w ? 40 : S.collide({ x, y: W.t.height(x, z), z }, .05) ? 0 : 110; } for (const q in S.sites[MAPID].spots) { const p = S.spot(MAPID, q), i = Math.floor((p.x - cx + r) / CELL), j = Math.floor((p.z - cz + r) / CELL); for (let v = -1; v < 2; v++) for (let u = -1; u < 2; u++) b[(j + v) * n + i + u] = 170; } writeFileSync(MAP, Buffer.concat([Buffer.from(`P5 ${n} ${n} 255\n`), b])); }
  return { edge, near(s, m) { const e = Math.ceil(m / CELL), i = Math.floor((s.x - cx + r) / CELL), j = Math.floor((s.z - cz + r) / CELL); let b = 1e9; for (let v = -e; v <= e; v++) for (let u = -e; u <= e; u++) { const l = seen.get((j + v) * n + i + u); if (!l) continue; const d = Math.hypot(u, v) * CELL; if (d <= m && l.some(y => Math.abs(y - s.y) < .8)) b = Math.min(b, d); } return b; }, size: seen.size * CELL * CELL };
}
for (const id in SPEC) {
  if (only.length && !only.includes(id)) continue; const st = S.sites[id]; if (!st) { fail(id, '町がない'); continue; } const e0 = bad, L = SPEC[id], miss = L.filter(n => !st.spots?.[n]); if (miss.length) fail(id, `場所がない ${miss.length}/${L.length}: ${miss.join(' ')}`);
  const sp = n => S.spot(id, n), all = Object.keys(st.spots || {}); for (const n of all) {
    const s = sp(n), f = W.floor(s.x, s.z, s.y + .1), d = s.y - f; if (Math.abs(d) > (SEAT.test(n) || LOOK.test(n) ? .6 : .13)) fail(id, `${n} が床から ${d.toFixed(2)}m`);
    if (!SEAT.test(n) && !LOOK.test(n)) { const p = { ...s }; S.collide(p, .24); const m = Math.hypot(p.x - s.x, p.z - s.z); if (m > .02) fail(id, `${n} が壁の中 (${m.toFixed(2)}m 押し出される)`); let h = 0; F.collide(s.x, s.z, .24, s.y, () => { h = 1; }); if (h) fail(id, `${n} が木の中`); }
  }
  for (const n of all) {      // 店の人と客
    if (!st.spots[n + '_c']) continue; const a = sp(n), b = sp(n + '_c'), d = Math.hypot(a.x - b.x, a.z - b.z), dy = a.y - b.y, look = LOOK.test(n); if ((d < 1.2 || d > 3.5) && !/^(arena|boss)$/.test(n)) (look || /balcony|tree/.test(n) ? warn : fail)(id, `${n} と ${n}_c の間が ${d.toFixed(2)}m`); if (Math.abs(dy) > .12 && !look) (/door|balcony/.test(n) && Math.abs(dy) < .5 ? warn : fail)(id, `${n} と ${n}_c の床の差 ${dy.toFixed(2)}m`);
    if (ang(Math.atan2(a.x - b.x, a.z - b.z) - b.yaw) > 50 * DEG) fail(id, `${n}_c が ${n} を向いていない`); if (KEEP.test(n) && ang(Math.atan2(b.x - a.x, b.z - a.z) - a.yaw) > 50 * DEG) fail(id, `${n} が客を向いていない`);
    if (KEEP.test(n)) { let t = 1, w = ''; for (const h of [1.28, 1.55]) for (const q of [-35, -17, 0, 17, 35]) { const y = a.yaw + q * DEG, k = W.ray({ x: a.x, y: a.y + h, z: a.z }, { x: a.x + Math.sin(y) * 2.5, y: a.y + h, z: a.z + Math.cos(y) * 2.5 }, .04); if (k < t) { t = k; w = `高さ${h} ${q}°`; } } if (t < .97) fail(id, `${n} の前が ${(t * 2.5).toFixed(1)}m でふさがる (${w})`); }
  }
  const c = st.c, r = Math.max(st.r + 14, ...all.map(n => Math.hypot(sp(n).x - c[0], sp(n).z - c[1]) + 12)), gates = all.filter(n => /^gate_/.test(n)), first = gates.length ? gates : [['path', 'entry', 'door_c', 'fire', 'farmer', 'view'].find(n => st.spots?.[n])].filter(Boolean); let area = 0;
  if (first.length) { const fl = flood([sp(first[0])], c[0], c[1], r); area = fl.size; if (!fl.edge) fail(id, '外から入れない'); for (const n of all) { if (st.spots[n + '_c'] && !/^(door|balcony|statue|myrtle)$/.test(n)) continue; const m = SEAT.test(n) || LOOK.test(n) ? (n === 'tree' || n === 'bell' || n === 'ship' ? 14 : 2.6) : .75; if (fl.near(sp(n), m) > m) fail(id, `${n} へ歩いて行けない`); } }
  for (const q of st.grow || []) {      // 物語の中で育つ物: 育つ前は何もなく、育つと幹に当たる
    const at = () => { const p = { x: q.p[0] + .1, y: q.p[1], z: q.p[2] }; return S.collide(p, .3); }; if (at()) fail(id, `育つ前の ${q.n} に当たる`); if (!S.grow(id, q.n, 1) || !at()) fail(id, `育った ${q.n} の幹に当たらない`); S.grow(id, q.n, .4); if (at()) fail(id, `育ちかけの ${q.n} に当たる`); S.grow(id, q.n, 0); if (!S.S[id].moves.some(m => m.grow && m.lo.length)) fail(id, `${q.n} の遠景がない`);
  }
  const kb = KB(id + '.bin'); if (!kb) fail(id, '近景がない'); if (kb > 1500) fail(id, `${id}.bin が ${kb.toFixed(0)}KB > 1500KB`); R.push(`${bad === e0 ? '○' : '✗'} ${id.padEnd(11)} 場所 ${String(L.length - miss.length).padStart(3)}/${String(L.length).padEnd(3)} 歩ける広さ ${area.toFixed(0).padStart(6)}㎡ 配置 ${String(st.place.length).padStart(3)} ${kb.toFixed(0).padStart(5)}KB`);
}
if (!only.length || only.includes('far')) { const k = KB('far.bin'); if (k > 400) fail('far', `far.bin ${k.toFixed(0)}KB > 400KB`); R.push(`${k > 400 ? '✗' : '○'} far.bin ${k.toFixed(0)}KB`); }

// ---- 内部 ----
for (const id in IN) {
  if (only.length && !only.includes(id)) continue; const e0 = bad; let I; try { I = await Interior.load(id, DIR); } catch (e) { fail(id, '読めない ' + e.message); continue; } const L = IN[id], miss = L.filter(n => !I.spots[n]); if (miss.length) fail(id, `場所がない: ${miss.join(' ')}`); const h = I.nav, e = I.spot('entry'); if (!e) continue;
  const seen = new Uint8Array(h.w * h.h), idx = (x, z) => Math.floor((z - h.z0) / h.cell) * h.w + Math.floor((x - h.x0) / h.cell), Q = [idx(e.x, e.z)]; seen[Q[0]] = 1; let area = 0; for (let q = 0; q < Q.length; q++) { const k = Q[q], x = h.x0 + (k % h.w + .5) * h.cell, z = h.z0 + (Math.floor(k / h.w) + .5) * h.cell, y = I.floor(x, z); area++; for (const [a, b] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) { const X = x + a * h.cell, Z = z + b * h.cell, i = idx(X, Z); if (X < h.x0 + 1 || Z < h.z0 + 1 || X > h.x0 + h.w * h.cell - 1 || Z > h.z0 + h.h * h.cell - 1 || seen[i] || I.dist(X, Z) < RAD) continue; if (Math.abs(I.floor(X, Z) - y) > .5) continue; seen[i] = 1; Q.push(i); } }
  const near = (x, z, m) => { let b = 1e9; const n = Math.ceil(m / h.cell), i0 = Math.floor((x - h.x0) / h.cell), j0 = Math.floor((z - h.z0) / h.cell); for (let j = Math.max(0, j0 - n); j <= Math.min(h.h - 1, j0 + n); j++) for (let i = Math.max(0, i0 - n); i <= Math.min(h.w - 1, i0 + n); i++) if (seen[j * h.w + i]) b = Math.min(b, Math.hypot(i - i0, j - j0) * h.cell); return b; };
  for (const n in I.spots) { const s = I.spot(n), lk = SEAT.test(n) || LOOK.test(n) || (I.spots[n + '_c'] && !/^boss/.test(n)), m = /^(egg|nest)$/.test(n) ? 9 : lk ? 4.5 : .6; if (near(s.x, s.z, m) > m) fail(id, `${n} へ歩いて行けない`); if (Math.abs(s.y - I.floor(s.x, s.z)) > (lk ? 1.2 : .2)) fail(id, `${n} が床から ${(s.y - I.floor(s.x, s.z)).toFixed(2)}m`); if (!lk && I.dist(s.x, s.z) < .3) fail(id, `${n} が壁の中`); }
  for (const r of I.rooms) if (near(r.x, r.z, r.r * .6) > r.r * .6) fail(id, `部屋 ${r.id} へ歩いて行けない`); I.chests.forEach((c, i) => { if (near(c[0], c[2], 1.8) > 1.8) fail(id, `宝箱 ${i} へ歩いて行けない`); }); for (const k of ['ores', 'flowers']) I[k].forEach((c, i) => { if (near(c[0], c[2], 2.2) > 2.2) fail(id, `${k} ${i} へ歩いて行けない`); });
  const bc = I.spot('boss_c') || (id === 'deep' ? I.spot('fire') : null); if (bc) { let far = 1e9; for (let a = 0; a < 24; a++) { const t = a * 15 * DEG; let q = 0; while (q < 24 && I.dist(bc.x + Math.sin(t) * q, bc.z + Math.cos(t) * q) >= (id === 'deep' && q < 2 ? 0 : .32)) q += .4; far = Math.min(far, q); } if (far < 5) fail(id, `決戦の場がせまい (${far.toFixed(1)}m)`); else if (far < 9) warn(id, `決戦の場 ${far.toFixed(1)}m`); }
  const kb = KB(id + '.bin'); if (kb > 2560) fail(id, `${id}.bin ${kb.toFixed(0)}KB > 2.5MB`); R.push(`${bad === e0 ? '○' : '✗'} ${id.padEnd(11)} 場所 ${String(L.length - miss.length).padStart(3)}/${String(L.length).padEnd(3)} 歩ける広さ ${(area * h.cell * h.cell).toFixed(0).padStart(6)}㎡ 部屋 ${I.rooms.length} 宝箱 ${I.chests.length} 鉱石 ${I.ores.length} 花 ${I.flowers.length} ${kb.toFixed(0).padStart(5)}KB`); I.dispose();
}
console.log('\n' + R.join('\n')); console.log(bad ? `NG ${bad}件 (注意 ${warns})` : `OK 町と内部の検査 (注意 ${warns})`); process.exit(bad ? 1 : 0);
