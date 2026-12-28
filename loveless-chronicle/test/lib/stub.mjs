// 画面と建物の代わり
import { hash2 } from '../../src/core/util.js';
import * as THREE from 'three';
export function fakeUI(g, V) {
  const o = { n: 0, ch: 0, miss: [], async say({ name, text, o: q, done }) { o.n++; if (typeof text !== 'string' || /undefined|NaN|\[object/.test(text)) throw new Error('台詞がおかしい: ' + name + ' ' + text); if (V) console.log('   ', name || '―', '|', text); done?.(); }, async choose(L) { o.ch++; return 0; }, fade() {}, async card(t, s) { if (V) console.log('   【', t, s || '', '】'); }, async gameover(q) { o.over = (o.over || 0) + 1; if (V) console.log('    倒れた'); return 'retry'; }, toast(t) { if (/undefined|NaN/.test(t)) throw new Error('知らせがおかしい: ' + t); if (V) console.log('    ・', t); }, async input(t, q) { return q?.def || ''; }, num() {}, result() {}, levelup() {}, scene() {}, async draw() { return 1; }, async credits() {}, async poem() {}, async jobResult() {}, async endTitle() {}, async inkName() {}, facility(k) { o.fac = k; if (V) console.log('    施設', k); } };
  return new Proxy(o, { get: (t, k) => { if (k in t || typeof k === 'symbol' || k === 'then') return t[k]; t.miss.push(k); return () => undefined; } });
}
export function fakeInterior(id) {
  const at = {}, spot = n => at[n] ||= (() => { const a = hash2(n.length * 7 + n.charCodeAt(0), n.charCodeAt(n.length - 1), 3) * 6.283, r = 6 + hash2(n.charCodeAt(1) || 1, n.length, 9) * 14; return { x: Math.cos(a) * r, y: 0, z: Math.sin(a) * r, yaw: a + Math.PI }; })();
  return { id, spots: {}, rooms: [{ id: 'a', x: 0, z: 0, r: 40, lv: 20 }], chests: [], ores: [], flowers: [], open: false, air: {}, group: new THREE.Group(), fake: 1, spot: (a, b) => spot(b ?? a), floor: () => 0, ceil: () => 12, dist: (x, z) => 60 - Math.hypot(x, z), collide: p => { const l = Math.hypot(p.x, p.z); if (l > 58) { p.x *= 58 / l; p.z *= 58 / l; return true; } return false; }, ray: () => 1, lights: () => [], update() {}, dispose() {} };
}
