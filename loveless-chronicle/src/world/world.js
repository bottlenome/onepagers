// 地面・壁・明かり・空気をひとまとめにした「世界」。屋外と内部を同じ呼び方で扱う
import * as THREE from 'three';
import { U } from '../gfx/env.js';
import { TAU, clamp, sat, lerp, damp, sstep, hash2 } from '../core/util.js';
import { areaOf, levelAt, townAt, spotAt, AREA_AIR, TOWNS, SPOTS, INNER } from './places.js';
import { Sites, Interior } from './site.js';

const tmp = { x: 0, y: 0, z: 0 };
export class World {
  constructor(eng) { this.e = eng; this.inner = null; this.innerId = null; this.blanks = []; this.extra = []; this.cache = new Map(); this.where = {}; this.fxLights = []; this.L = []; this.lt = 0; }
  async load(base, onStep, shape) {
    this.base = base; const [, sites] = await Promise.all([this.e.loadWorld(base + 'world/terrain.bin', shape).then(() => onStep?.('地形')), Sites.load(base + 'world/sites/').catch(e => { console.warn('sites', e); return null; })]); this.sites = sites; const F = this.e.flora, T = this.e.terrain; onStep?.('町');
    sites?.paint?.(T); this.nTree = F.scatter((x, z) => !!sites?.inside?.(x, z) || !!townAt(x, z, -8) || !!spotAt(x, z, -4)); if (sites) { for (const f of sites.flora) F.add(...f); this.e.outdoor.add(sites.group); } else F.add('lilac', -545, 262, 1, .3); onStep?.('森'); this.t = T;
  }
  async enter(id) {     // 内部へ
    let I = this.cache.get(id); if (!I) { this.wait = (this.wait || 0) + 1; try { I = await Interior.load(id, this.base + 'world/sites/'); } finally { this.wait--; } this.cache.set(id, I); } if (this.inner) this.inner.group.removeFromParent(); this.inner = I; this.innerId = id; this.e.scene.add(I.group); this.e.outdoor.visible = false; this.e.sky.visible = !!I.open; this.e.env.indoor = I.lightEnv ? (u => I.lightEnv(u)) : null; return I;
  }
  leave() { if (!this.inner) return; this.inner.group.removeFromParent(); this.inner = null; this.innerId = null; this.e.outdoor.visible = true; this.e.sky.visible = true; this.e.env.indoor = null; }
  spot(site, name) { const s = this.inner && this.innerId === site ? this.inner.spot(name) : this.sites?.spot(site, name); if (s) return s; const c = (TOWNS[site] || SPOTS[site])?.c; if (!c) return null; const a = hash2(name.length * 7 + name.charCodeAt(0), name.charCodeAt(name.length - 1), 3) * TAU, x = c[0] + Math.cos(a) * 10, z = c[1] + Math.sin(a) * 10; return { x, y: this.floor(x, z), z, yaw: a + Math.PI, miss: 1 }; }
  // ---- 足もと ----
  floor(x, z, y = 1e4) { if (this.inner) return this.inner.floor(x, z, y); const h = this.t.height(x, z), s = this.sites ? this.sites.floor(x, z, y) : -Infinity; return s > h ? s : h; }
  water(x, z) { return this.inner ? -1e3 : this.e.water.waterAt(x, z); }
  depth(x, z, y) { return this.inner ? 0 : this.water(x, z) - y; }
  surface(x, z, y) { if (this.inner) return this.innerId === 'tower' || this.innerId === 'throne' ? 'stone' : this.innerId === 'mine' ? 'dirt' : 'stone'; if (this.depth(x, z, y) > .05) return 'water'; if (this.sites && this.sites.floor(x, z, y) > this.t.height(x, z) + .02) return 'wood'; const b = this.t.biome(x, z); if (U.uBlankN.value && this.blankAt(x, y, z) > .5) return 'paper'; if (this.t.ctrl(0, x, z) > .4) return 'dirt'; if (townAt(x, z, -10)) return 'stone'; return b.waste > .5 ? 'sand' : b.mount > .5 ? 'stone' : 'grass'; }
  // 円のまま動かす。壁・木・急な坂・深い水で止まる
  move(p, r, dx, dz, o = {}) {
    const L = Math.hypot(dx, dz), n = Math.max(1, Math.ceil(L / .22)); let hit = false;
    for (let i = 0; i < n; i++) {
      const ox = p.x, oz = p.z; tmp.x = p.x + dx / n; tmp.z = p.z + dz / n; tmp.y = p.y;
      if (this.inner) { if (this.inner.collide(tmp, r)) hit = true; const f = this.inner.floor(tmp.x, tmp.z, p.y + 1); if (!(f > -900) || (!o.air && f - p.y > .9)) { tmp.x = ox; tmp.z = oz; hit = true; } }
      else {
        if (this.sites?.collide(tmp, r)) hit = true; this.e.flora.collide(tmp.x, tmp.z, r, p.y, (c, d) => { hit = true; const k = (r + c.r) / Math.max(d, .01); tmp.x = c.x + (tmp.x - c.x) * k; tmp.z = c.z + (tmp.z - c.z) * k; });
        if (!o.free) { const e = .5, l = Math.hypot(tmp.x - ox, tmp.z - oz) || 1e-6, ux = (tmp.x - ox) / l, uz = (tmp.z - oz) / l, f0 = this.floor(ox, oz, p.y + .5); const f1 = this.floor(tmp.x + ux * e, tmp.z + uz * e, Math.max(p.y, f0) + .6); if (!o.air && f1 - f0 > 1.12 * (e + l)) { const nx = this.t.height(ox + 1, oz) - this.t.height(ox - 1, oz), nz = this.t.height(ox, oz + 1) - this.t.height(ox, oz - 1), q = nx * nx + nz * nz || 1, k = (tmp.x - ox) * nx + (tmp.z - oz) * nz; if (k > 0) { tmp.x -= nx * k / q; tmp.z -= nz * k / q; } hit = true; if (this.floor(tmp.x, tmp.z, p.y + .6) - f0 > .5) { tmp.x = ox; tmp.z = oz; } }
          const f2 = this.floor(tmp.x, tmp.z, p.y + .6); if (this.water(tmp.x, tmp.z) - f2 > (o.wade || 1.15) && this.water(tmp.x, tmp.z) - f2 > this.water(ox, oz) - this.floor(ox, oz, p.y + .6)) { tmp.x = ox; tmp.z = oz; hit = true; } if (Math.max(Math.abs(tmp.x), Math.abs(tmp.z)) > 735) { tmp.x = ox; tmp.z = oz; hit = true; } }
      }
      p.x = tmp.x; p.z = tmp.z;
    }
    return hit;
  }
  // a から b へ。さえぎられる所までの割合
  ray(a, b, r = .2) { if (this.inner) return this.inner.ray(a, b, r); let t = this.sites ? this.sites.ray(a, b, r) : 1; const n = 8; for (let i = 1; i <= n; i++) { const k = i / n * t, x = lerp(a.x, b.x, k), y = lerp(a.y, b.y, k), z = lerp(a.z, b.z, k); if (y < this.t.height(x, z) + r) { let lo = (i - 1) / n * t, hi = k; for (let q = 0; q < 5; q++) { const m = (lo + hi) / 2; if (lerp(a.y, b.y, m) < this.t.height(lerp(a.x, b.x, m), lerp(a.z, b.z, m)) + r) hi = m; else lo = m; } return lo; } } return t; }
  sees(a, b) { return this.ray({ x: a.x, y: a.y + 1.2, z: a.z }, { x: b.x, y: b.y + 1.2, z: b.z }, .05) > .97; }
  // ---- いまいる所 ----
  locate(x, z) {
    if (this.inner) { const R = this.inner.rooms || []; let best = null, bd = 1e9; for (const r of R) { const d = Math.hypot(x - r.x, z - r.z) - r.r; if (d < bd) { bd = d; best = r; } } return { inner: this.innerId, area: INNER[this.innerId].area, name: INNER[this.innerId].name, lv: best?.lv || 0, room: best?.id, music: INNER[this.innerId].music }; }
    const town = townAt(x, z), spot = town ? null : spotAt(x, z), b = this.t.biome(x, z), area = areaOf(b); return { town, spot, area, b, lv: levelAt(area, x, z), name: town ? TOWNS[town].name : spot ? SPOTS[spot].name : null, safe: !!town || !!spot };
  }
  // ---- 余白 ---- [x,y,z,r,(目標の半径)]
  setBlanks(L) { const old = this.blanks; this.blanks = L.map(b => { const o = old.find(q => q.id === b.id); return { ...b, now: o ? o.now : b.from ?? b.r }; }); }
  blankAt(x, y, z) { let k = 0; for (const b of this.blanks) k = Math.max(k, 1 - sstep(b.now * .8, b.now, Math.hypot(x - b.x, (y - b.y) * .55, z - b.z))); return k; }
  update(dt, cam, focus) {
    if (this.inner) this.inner.update?.(cam, dt); else if (!this.wait) this.sites?.update(cam, dt); const near = this.blanks.filter(b => { b.now += clamp(b.r - b.now, -(b.v || 6) * dt, (b.v || 6) * dt); return b.now > .1; }).sort((a, b) => (Math.hypot(a.x - focus.x, a.z - focus.z) - a.now) - (Math.hypot(b.x - focus.x, b.z - focus.z) - b.now)).slice(0, 6); U.uBlankN.value = this.inner && !this.innerBlank ? 0 : near.length; near.forEach((b, i) => U.uBlank.value[i].set(b.x, b.y, b.z, b.now));
    if (!this.inner && !this.airLock) { const b = this.t.biome(focus.x, focus.z), w = {}; for (const [k, a] of [['grassland', b.grass], ['mountain', b.mount], ['lost_forest', b.forest], ['demon_forest', b.demon], ['wasteland', b.waste]]) if (a > .02) w[AREA_AIR[k]] = a; const dl = Math.hypot(focus.x - 430, focus.z + 440), dt2 = Math.hypot(focus.x - 610, focus.z + 610); const l = sstep(150, 70, dl), t = sstep(170, 80, dt2); if (l > 0) { for (const k in w) w[k] *= 1 - l; w.last = l * (1 - (this.healed || 0)); } if (t > 0) { for (const k in w) w[k] *= 1 - t; w.tower = t * (1 - (this.healed || 0)); } if (!Object.values(w).some(v => v > 0)) w.grass = 1; this.e.env.setAir(w, this.snapAir, dt); this.snapAir = false; }
    this.lights(focus, cam);
  }
  lights(focus) {
    const night = sat(1 - U.uAmbSky.value.y * 4.2), out = []; const src = this.inner || this.sites; if (src?.lights) for (const l of src.lights(focus, 9, night)) out.push(l); for (const l of this.extra) out.push(l);
    for (const l of this.fxLights) { const k = l.k * (1 - l.t / l.life); out.push({ x: l.x, y: l.y, z: l.z, r: l.col[0] * k, g: l.col[1] * k, b: l.col[2] * k, range: l.range, pri: 1 }); }
    out.sort((a, b) => (b.pri || 0) - (a.pri || 0) || ((a.x - focus.x) ** 2 + (a.z - focus.z) ** 2) - ((b.x - focus.x) ** 2 + (b.z - focus.z) ** 2)); const n = Math.min(10, out.length); U.uLightN.value = n; for (let i = 0; i < n; i++) { const l = out[i]; U.uLightP.value[i].set(l.x, l.y, l.z, l.range); U.uLightC.value[i].set(l.r, l.g, l.b, 0); }
  }
}
