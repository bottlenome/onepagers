// 小道具: 宝箱、鉱石、道しるべの石、花、流し灯
import * as THREE from 'three';
import { lib } from '../anim/person.js';
import { Look } from '../gfx/materials.js';
import { COL, F } from '../gfx/fx.js';
import { TAU, rand, sat } from '../core/util.js';
const looks = new Map();
export class Prop {
  constructor(g, id, x, y, z, yaw = 0, s = 1, o = {}) { this.g = g; this.id = id; this.pos = new THREE.Vector3(x, y, z); this.group = new THREE.Group(); this.group.position.copy(this.pos); this.group.rotation.y = yaw; this.group.scale.setScalar(s); this.t = Math.random() * 5; this.o = o; this.looks = []; if (id) this.part(id, o.own); g.actors.add(this.group); }
  part(id, own) { const geo = lib.prop?.(id); if (!geo) return null; let L = own ? null : looks.get(id); if (!L) { L = new Look({ ...(geo.userData.pal || {}), ...(own || {}) }, { outline: .0018, double: 1 }); L.m = [L.material(false), L.material(true)]; if (!own) looks.set(id, L); } const p = new THREE.Group(); L.m.forEach((mt, i) => { const m = new THREE.Mesh(geo, mt); if (!i) m.layers.enable(1); p.add(m); }); this.group.add(p); this.looks.push(L); return p; }
  dispose() { this.gone = true; this.group.removeFromParent(); }
}
export class Chest extends Prop {
  constructor(g, x, y, z, yaw, opened) { super(g, 'chest', x, y, z, yaw, 1); this.lid = this.part('chest_lid'); if (this.lid) this.lid.position.set(0, .40, -.26); this.set(opened ? 1 : 0); }
  set(k) { this.k = k; if (this.lid) this.lid.rotation.x = -k * 1.75; }
  open() { const g = this.g, p = this.pos; g.sfx('chest', p); const f = () => { this.set(Math.min(1, this.k + .045 * (1.4 - this.k))); if (this.k < 1 && !this.gone) g.later(.016, f); }; f(); g.later(.25, () => { g.fxs.light(p.x, p.y + .7, p.z, COL.gold, 6, 1, 2); g.fxs.burst(16, p.x, p.y + .5, p.z, { col: [COL.gold, COL.paper], frame: [F.star, F.scrap], add: 1, v0: .6, v1: 2.4, dy: 2, l0: .5, l1: 1.2, s0: .04, s1: .12, drag: 1.4 }); }); }
}
// ひかりの目印。近づくほど、はっきり見える
export function glint(g, p, dt, o = {}) { p.gl = (p.gl || 0) - dt; if (p.gl > 0) return; p.gl = rand(.12, .3); const a = Math.random() * TAU, r = rand(.1, .5) * (o.r || 1); g.fxs.one({ x: p.pos.x + Math.cos(a) * r, y: p.pos.y + rand(.1, .8) * (o.h || 1), z: p.pos.z + Math.sin(a) * r, vy: rand(.2, .6), life: rand(.7, 1.4), s0: .02, s1: .09, col: o.col || COL.gold, frame: F.star, add: 1, drag: 0, vr: 2 }); }
