// 町の人: 立つ、歩く、こちらを見る、話す
import * as THREE from 'three';
import { Actor } from './actor.js';
import { TAU, hyp, rand, damp, dampAngle, wrapPi } from '../core/util.js';
export class Npc extends Actor {
  constructor(g, body, o = {}) { super(g, body, { team: 'npc', name: o.name || '', hp: 100, weight: 1 }); this.o = o; this.key = o.key; this.untouch = true; this.idleAct = o.act; this.path = o.path; this.walkV = o.speed || 1.1; this.turn = 6; this.i = 0; this.dir = 1; this.wait = rand(0, 3); this.yaw0 = this.yaw; this.solid = o.solid; this.seat = o.seat; if (o.act) body.act(o.act); }
  setIdle(a) { this.idleAct = a; if (a) this.body.act(a); else this.body.stop?.(); }
  think(dt) {
    const g = this.g, h = g.hero, d = h ? hyp(h.pos.x - this.pos.x, h.pos.z - this.pos.z) : 99; this.body.lookPos = this.look || (g.photo && d < 14 ? g.photo : 0) || (d < 5.5 && !this.o.blind && h ? h.lookPoint : null); this.wantX = this.wantZ = 0; if (this.body.talking > 0) this.body.talking -= dt;
    if (this.talkTo) { if (!this.seat) this.faceTo = this.to(this.talkTo); return; } this.faceTo = undefined; if (this.path && this.path.length > 1) { if (d < 1.6) { this.faceTo = this.to(h); return; } if (this.wait > 0) { this.wait -= dt; return; } const t = this.path[this.i], dx = t[0] - this.pos.x, dz = t[1] - this.pos.z, l = hyp(dx, dz); if (l < .5) { if (Math.random() < .3) this.wait = rand(1.5, 5); const n = this.path.length; if (this.o.ring) this.i = (this.i + 1) % n; else { if (this.i + this.dir < 0 || this.i + this.dir >= n) this.dir *= -1; this.i += this.dir; } return; } this.wantX = dx / l * this.walkV; this.wantZ = dz / l * this.walkV; if (this.hitWall) { this.sT = (this.sT || 0) + dt; if (this.sT > 1.5) { this.sT = 0; this.dir *= -1; this.i = Math.max(0, Math.min(this.path.length - 1, this.i + this.dir)); } } return; }
    if (!this.seat && Math.abs(wrapPi(this.yaw - this.yaw0)) > .02) this.faceTo = this.yaw0; if (!this.body.a && this.idleAct) this.body.act(this.idleAct); else if (!this.body.a && !this.idleAct && Math.random() < dt * .05) this.body.act(this.o.gest || (Math.random() < .5 ? 'think' : 'nod'), { fade: .3 });
  }
}
