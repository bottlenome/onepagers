// 画面の部品: 要素づくり、重なり、キー・パッド・指で共通の選択移動
import { icon } from './icons.js';
export const h = (tag, p, ...kids) => {
  const [t, ...c] = tag.split('.'), e = document.createElement(t || 'div'); if (c.length) e.className = c.join(' '); if (p !== undefined && p !== null && (typeof p !== 'object' || p instanceof Node || Array.isArray(p))) { kids.unshift(p); p = null; }
  for (const k in p || {}) { const v = p[k]; if (v === undefined || v === null || v === false) continue; if (k.startsWith('on')) e.addEventListener(k.slice(2), v); else if (k === 'html') e.innerHTML = v; else if (k === 'style' && typeof v === 'object') for (const s in v) e.style.setProperty(s, v[s]); else if (k === 'cls') e.className += ' ' + v; else if (k in e && typeof v !== 'string') e[k] = v; else e.setAttribute(k, v === true ? '' : v); } add(e, kids); return e;
};
export const add = (e, kids) => { for (const k of kids.flat(9)) if (k !== null && k !== undefined && k !== false && k !== '') e.append(k instanceof Node ? k : String(k)); return e; };
// 中身を入れかえる。null や空は飛ばす(素の replaceChildren は null を「null」という字にしてしまう)
export const refill = (e, ...kids) => { e.replaceChildren(); return add(e, kids); };
export const ic = (id, cls = '') => { const t = document.createElement('template'); t.innerHTML = icon(id, cls); return t.content.firstChild; };
export const frag = s => { const t = document.createElement('template'); t.innerHTML = s; return t.content; };
export const num = n => Math.round(n).toLocaleString('ja-JP');
export const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
// 変わったときだけ書きかえる
export const setText = (e, v) => { if (e._t !== v) { e._t = v; e.textContent = v; } }, setVar = (e, k, v) => { const c = e._v || (e._v = {}); if (c[k] !== v) { c[k] = v; e.style.setProperty(k, v); } }, setCls = (e, k, on) => { const c = e._c || (e._c = {}); on = !!on; if (c[k] !== on) { c[k] = on; e.classList.toggle(k, on); } };

export const KEYS = {
  kb: { move: 'WASD', cam: 'マウス', sprint: 'Shift長押し', atk: '左クリック', dodge: 'Shift', jump: 'Space', skill: '1〜4', ult: 'R', stance: 'Q', lock: 'F', auto: 'T', interact: 'E', item: 'H', map: 'M', menu: 'Esc', ok: 'Enter', back: 'Esc', alt: 'X', tabL: 'Q', tabR: 'R', s0: '1', s1: '2', s2: '3', s3: '4', photo: 'P' },
  pad: { move: '左スティック', cam: '右スティック', sprint: 'B長押し', atk: 'X', dodge: 'B', jump: 'A', skill: 'LB+ABXY', ult: 'LT+RT', stance: 'RB', lock: 'R3', auto: '十字上', interact: 'Y', item: '十字下', map: 'View', menu: 'Menu', ok: 'A', back: 'B', alt: 'Y', tabL: 'LB', tabR: 'RB', s0: 'LB+X', s1: 'LB+Y', s2: 'LB+A', s3: 'LB+B', photo: '' },
  touch: { move: '左側をなぞる', cam: '右側をなぞる', sprint: 'を長押し', skill: 'まわりの丸', stance: '標・猛・守の字', lock: '敵をたたく', auto: '「オート」', interact: '出てくる札', map: '丸い地図' },
};
export const kbd = (ui, k, cls = '') => { const e = h('kbd.k' + (cls && '.' + cls)); e.dataset.k = k; label(e, ui.mode); return e; };
// 指のときは、キーの名のかわりに、ボタンと同じ絵を出す
const TOUCH_IC = { atk: 'attack', dodge: 'dodge', sprint: 'dodge', jump: 'jump', ult: 'pen', item: 'herb' };
export const label = (e, mode) => { const k = e.dataset.k, t = KEYS[mode]?.[k] ?? '', p = mode === 'touch' && TOUCH_IC[k]; e.replaceChildren(...(p ? [ic(p)] : []), t); e.hidden = !t && !p; };

// 重なり。いちばん上だけがキーを受けとる
export class Layers {
  constructor(ui, root) { this.ui = ui; this.root = root; this.L = []; root.addEventListener('pointermove', e => { if (e.pointerType === 'touch' || (e.movementX === 0 && e.movementY === 0)) return; const f = e.target.closest?.('[data-f]'); const T = this.top; if (f && T && T.el.contains(f) && T.cur !== f) this.focus(T, f, 1); }); root.addEventListener('click', e => { const f = e.target.closest?.('[data-f]'), T = this.top; if (f && T?.el.contains(f)) this.focus(T, f, 1); }, true); }
  get top() { return this.L.at(-1); }
  push(el, o = {}) { const y = { el, ...o, cur: null }; if (this.top?.cur) this.top.cur.classList.remove('on'); this.L.push(y); el.classList.add('layer'); if (!el.isConnected) this.root.append(el); requestAnimationFrame(() => el.classList.add('in')); const f = o.first instanceof Node ? o.first : o.first ? el.querySelector(o.first) : el.querySelector('[data-f]:not([disabled])'); if (f && o.focus !== false) this.focus(y, f, 1); return y; }
  pop(y, t = 260) { const i = this.L.indexOf(y); if (i < 0) return; this.L.splice(i, 1); y.dead = true; y.el.classList.remove('in'); y.el.classList.add('out'); if (y.keep) { y.el.remove(); y.el.classList.remove('out', 'layer'); } else setTimeout(() => y.el.remove(), t); y.onpop?.(); const T = this.top; if (T?.cur?.isConnected) T.cur.classList.add('on'); }
  items(y = this.top) { return [...y.el.querySelectorAll('[data-f]')].filter(e => !e.disabled && e.offsetParent !== null); }
  focus(y, e, quiet) { if (y.cur === e) return; y.cur?.classList.remove('on'); y.cur = e; if (!e) return; e.classList.add('on'); if (!quiet) { this.ui.sfx('ui_move'); e.scrollIntoView({ block: 'nearest', inline: 'nearest' }); } e._focus?.(e); y.onfocus?.(e); }
  // 中身を作りなおした後、同じ所に戻す
  refocus(y, key) { const L = this.items(y); const e = (key !== undefined && L.find(e => e.dataset.f === String(key))) || L[0]; y.cur = null; if (e) this.focus(y, e, 1); }
  nav(y, dir) {
    const L = this.items(y); if (!L.length) return false; const c = y.cur && L.includes(y.cur) ? y.cur : null; if (!c) { this.focus(y, L[0]); return true; } const a = c.getBoundingClientRect(), ax = (a.left + a.right) / 2, ay = (a.top + a.bottom) / 2, V = dir === 'up' || dir === 'down', s = dir === 'up' || dir === 'left' ? -1 : 1; let b = null, bs = 1e9; for (const e of L) { if (e === c) continue; const r = e.getBoundingClientRect(), x = (r.left + r.right) / 2, y0 = (r.top + r.bottom) / 2, m = V ? (s > 0 ? r.top - a.bottom : a.top - r.bottom) : (s > 0 ? r.left - a.right : a.left - r.right), k = V ? (y0 - ay) * s : (x - ax) * s; if (k < 3 || m < -Math.min(V ? a.height : a.width, V ? r.height : r.width) * .55) continue; const o = V ? Math.max(0, Math.max(r.left - a.right, a.left - r.right)) + Math.abs(x - ax) * .22 : Math.max(0, Math.max(r.top - a.bottom, a.top - r.bottom)) + Math.abs(y0 - ay) * .35; const q = Math.max(0, m) + o * 2.4; if (q < bs) { bs = q; b = e; } }
    if (!b && y.wrap !== false && V) { const S = L.filter(e => { const r = e.getBoundingClientRect(); return r.left < a.right && r.right > a.left; }); b = s > 0 ? S[0] : S.at(-1); if (b === c) b = null; } if (b) { this.focus(y, b); return true; } return false;
  }
  key(k, rep, code) {
    const y = this.top; if (!y) return false; if (y.key?.(k, rep, code) === true) return true; const c = y.cur?.isConnected ? y.cur : null; if (k === 'left' || k === 'right' || k === 'up' || k === 'down') { if (c?._key?.(k, rep) === true) return true; this.nav(y, k); return true; } if (rep) return true;
    if (k === 'ok') { if (c && !c.disabled) c.click(); else if (c) this.ui.sfx('ui_error'); return true; } if (k === 'back' || (k === 'menu' && y.back)) { if (y.back) { this.ui.sfx('ui_cancel'); y.back(); } return true; } if (k === 'tabL' || k === 'tabR' || k === 'tab') { y.tab?.(k === 'tabL' ? -1 : 1); return true; } if (k === 'alt') { c?._alt?.(); return true; } return true;
  }
}
// 選べる行・ボタン
export const btn = (ui, kids, fn, o = {}) => { const e = h('button.' + (o.cls || 'btn'), { type: 'button', disabled: o.off || undefined }, kids); e.dataset.f = o.id ?? ''; e.addEventListener('click', ev => { ev.stopPropagation(); if (o.snd !== 0) ui.sfx(o.snd || 'ui_ok'); fn?.(ev); }); if (o.focus) e._focus = o.focus; if (o.key) e._key = o.key; if (o.alt) e._alt = o.alt; return e; };
// つまみ(左右で増減、指でなぞれる)
export function slider(ui, v, fn, o = {}) { const mn = o.min ?? 0, mx = o.max ?? 1, st = o.step ?? .1, f = h('i'), t = h('b'), e = h('div.sl', { tabindex: -1 }, h('span.sl-b', f), t); e.dataset.f = o.id ?? ''; const show = () => { f.style.width = (v - mn) / (mx - mn) * 100 + '%'; t.textContent = o.fmt ? o.fmt(v) : Math.round(v * 100); }; const set = (n, snd) => { n = Math.max(mn, Math.min(mx, Math.round(n / st) * st)); n = +n.toFixed(4); if (n === v) return; v = n; show(); fn(v); if (snd) ui.sfx('ui_move'); }; e._key = (k, rep) => { if (k !== 'left' && k !== 'right') return false; set(v + (k === 'right' ? st : -st) * (rep && o.fast ? o.fast : 1), 1); return true; }; const bar = e.firstChild, at = ev => { const r = bar.getBoundingClientRect(); set(mn + (ev.clientX - r.left) / r.width * (mx - mn)); }; bar.addEventListener('pointerdown', ev => { try { bar.setPointerCapture(ev.pointerId); } catch { } e._d = 1; at(ev); }); bar.addEventListener('pointermove', ev => { if (e._d) at(ev); }); for (const q of ['pointerup', 'pointercancel']) bar.addEventListener(q, () => { if (e._d) ui.sfx('ui_ok'); e._d = 0; }); e.set = set; show(); return e; }
// 横にならんだ選択肢
export function pickRow(ui, opts, i, fn, o = {}) { const e = h('div.pk'), L = opts.map((t, k) => { const b = h('span', t); b.addEventListener('click', ev => { ev.stopPropagation(); set(k); }); return b; }); add(e, L); e.dataset.f = o.id ?? ''; const show = () => L.forEach((b, k) => b.classList.toggle('sel', k === i)); const set = k => { if (k === i) return; i = k; show(); ui.sfx('ui_ok'); fn(i); }; e._key = k => { if (k !== 'left' && k !== 'right') return false; set((i + (k === 'right' ? 1 : -1) + opts.length) % opts.length); return true; }; e.addEventListener('click', () => { }); show(); return e; }
