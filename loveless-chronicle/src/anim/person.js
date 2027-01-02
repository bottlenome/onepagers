// 人物: 部品の組み立て、姿勢の合成、武器、表情、揺れもの
import * as THREE from 'three';
import { loadBin, merge, makeBones } from '../gfx/models.js';
import { Look, hex } from '../gfx/materials.js';
import { CharaLook } from '../gfx/chara.js';
import { loadFace, FaceMesh, weights } from './face.js';
import { loadToon, ToonHead, TOON } from './toon.js';
import { lend, giveBack } from '../gfx/lod.js';
import { HumanRig, Springs, P, N } from './rig.js';
import { addIndex, splitIndex } from './hand.js';
import { STANCE, ACT, stance, clip, sample } from './acts.js';
import { gait, cycle } from './gait.js';
import { TAU, clamp, sat, lerp, damp, wrapPi, hyp } from '../core/util.js';

// ---- 部品棚 ----
export const lib = {
  base: 'assets/models/', info: null, part: new Map(), wait: new Map(), geo: new Map(), wgeo: new Map(), pgeo: new Map(), weap: null, props: null,
  async init(base) { if (base) this.base = base; const [i, m, w] = await Promise.all([fetch(this.base + 'people/people.json').then(r => r.json()), fetch(this.base + 'people/more.json').then(r => r.ok ? r.json() : null).catch(() => null), loadBin(this.base + 'weapons.bin'), loadBin(this.base + 'props.bin').then(b => { this.props = b.meshes; })]); if (m) { for (const k of ['skels', 'H', 'grip']) Object.assign(i[k], m[k]); i.parts.push(...m.parts); } for (const k in i.skels) if (i.grip[k]) i.skels[k] = addIndex(i.skels[k], i.grip[k], k); this.info = i; this.weap = w.meshes; this.has = new Set([...i.parts, ...TOON]); },
  need(names) { return Promise.all([...new Set(names)].filter(n => this.has.has(n) && !this.part.has(n)).map(n => this.wait.get(n) || this.wait.set(n, (/^t(face|hair)_/.test(n) ? loadToon(this.base + 'people/' + n + '.bin') : n.startsWith('face_') ? loadFace(this.base + 'people/' + n + '.bin') : loadBin(this.base + 'people/' + n + '.bin').then(b => b.meshes[n])).then(b => { this.part.set(n, b); this.wait.delete(n); })).get(n))); },
  prop(id) { let g = this.pgeo.get(id); if (!g && this.props?.[id]) { g = merge([this.props[id]]); g.computeBoundingSphere(); g.userData = this.props[id].meta || {}; this.pgeo.set(id, g); } return g; },
  weapon(id) { let g = this.wgeo.get(id); if (!g && this.weap[id]) { g = merge([this.weap[id]]); g.userData = { ...this.weap[id].meta, far: g.userData.far }; this.wgeo.set(id, g); } return g; },
};
// 顔の型。age で選ぶ(girl lady boy prince man big kid oldm oldf。big は大柄な体の首に合わせた man)。耳は head: 'elf' で長くなる
export const faceOf = s => s.toon ? null : s.head === null || s.parts ? s.mask || null : `face_${s.age || { A: 'boy', B: 'girl', C: 'big' }[s.kind || 'A']}_${s.head === 'elf' ? 'e' : 'h'}`;
// 顔の型ごとの色づけ: [くちびるの色, ほほの赤み, 目もとの影, ほお骨の陰](口の高さと幅は、顔のファイルの eye.m から取る)
// 目の色を決めていない人の色。年を重ねた人は、くすませる
const IRIS = { man: ['#2e3644', '#7c8fa4'], big: ['#3a2c24', '#8c7258'], oldm: ['#343942', '#87919b'], oldf: ['#3a2f2a', '#8a745f'] };
const PAINT = { girl: [.62, .62, .34, 0], lady: [.80, .42, .50, .2], boy: [.20, .20, .34, .5], prince: [.15, .06, .62, 1], big: [.20, .14, .55, 1], man: [.20, .12, .55, 1], kid: [.50, .85, .22, 0], oldm: [.16, .14, .50, 1], oldf: [.42, .36, .50, .6] };
// 高い立ちえりの上端の高さ(m)。これより下の、えりの内側の髪は描かない
const COLLAR = { wear_archmage_A: 1.520, wear_archmage_B: 1.442, wear_dark_elf_A: 1.474, wear_legend_mage_A: 1.502 };
const bodyParts = s => { const k = s.kind || 'A', o = []; if (s.outfit) o.push(`wear_${s.outfit}_${k}`); if (s.hair && !s.toon) o.push('hair_' + s.hair); if (s.beard) o.push('beard_' + s.beard); for (const g of s.gear || []) o.push('gear_' + g); for (const g of s.parts || []) o.push(g); return o; };
export const partsOf = s => { const o = bodyParts(s), f = faceOf(s); if (f) o.push(f); if (s.toon) o.push('tface_' + s.toon.face, 'thair_' + s.toon.hair); return o; };

// アニメ風の塗りの頭(anim/toon.js)を付ける人は、服に付いている首を外す。首は頭の側にある
function uncollar(g, H) { const P = g.attributes.position.array, M = g.attributes.aMat.array, I = g.index.array, o = [], y = H[1] - .150 * (H[1] / 1.603), on = i => M[i * 4 + 3] === 5 && P[i * 3 + 1] > y && Math.abs(P[i * 3]) < .12; for (let i = 0; i < I.length; i += 3) if (!(on(I[i]) && on(I[i + 1]) && on(I[i + 2]))) o.push(I[i], I[i + 1], I[i + 2]); g.setIndex(new THREE.BufferAttribute(new I.constructor(o), 1)); }
// この頭にかぶせるときの、かぶりものの合わせ方: 大きくする割合, ずらす量(高さ, 前 m), 中に髪をおさめる形([ふちの高さ, 前へ行くほど上がる割合, なじませる幅], 中心[高さ, 前], 半径[横, 縦, 前後]。単位は頭の絵の px)
const HAT = { gear_bandana: [1.30, 0, .006, [[141, .40, 46], [110, -24], [184, 238, 216]]], gear_cap_priest: [1.22, -.004, .008, [[150, .24, 46], [110, -14], [224, 186, 226]]], gear_hat_mage: [1.17, -.004, .010, [[128, .30, 40], [126, -12], [222, 330, 228]]] };
const fit = (m, [k, dy, dz], H) => ({ m, mtx: new THREE.Matrix4().makeTranslation(H[0], H[1] + dy, H[2] + dz).scale(tv.set(k, k, k)) });
// ---- 表情 ----  目の開き, 笑い目, 眉[高さ 角度 そり], 口[幅 口角 開き], 頬
export const FACE = {
  neutral: [1, 0, 0, -.06, 1, .0150, .4, 0, .35], smile: [.94, .22, .0012, -.10, 1.2, .0182, 1.25, 0, .5], joy: [0, 1, .003, -.12, 1.3, .0190, 1.1, .55, .7], soft: [.80, .30, .0010, -.16, 1.1, .0160, .95, 0, .5],
  sad: [.88, 0, .0022, -.42, .5, .0112, -.42, 0, .35], cry: [.72, .10, .0034, -.54, .5, .0106, -.34, .12, .85, 1], angry: [.90, 0, -.0032, .34, .4, .0140, -.7, 0, .3], serious: [.88, 0, -.0014, .10, .6, .0135, -.1, 0, .25], shout: [1.04, 0, -.0024, .32, .5, .0150, -.8, .95, .35],
  surprise: [1.18, 0, .0062, -.10, 1.4, .0092, 0, .85, .35], pain: [.12, 0, -.0030, .22, .3, .0150, -.7, .45, .3], closed: [0, 0, .0008, -.14, 1, .0140, .5, 0, .35], shy: [.62, .2, .0020, -.22, 1, .0110, .5, 0, 1.0], tired: [.52, 0, .0004, -.18, .5, .0130, -.2, 0, .2], worry: [1, 0, .0026, -.36, .7, .0108, -.34, 0, .3], laugh: [0, 1, .004, -.12, 1.3, .0205, 1.0, 1, .7], tears: [.80, .34, .0028, -.38, .9, .0165, .75, 0, .85, 1], empty: [.86, 0, 0, -.05, .7, .0130, 0, 0, .1],
};

// ---- 揺れもの ----
const LEG = [['legL', 'shinL', .088], ['shinL', 'footL', .070], ['legR', 'shinR', .088], ['shinR', 'footR', .070]], axis = new THREE.Vector3(), lq = new THREE.Quaternion(), tv = new THREE.Vector3(), tq = new THREE.Quaternion();
const swing = (r, s, a = 'leg', b = 'shin') => { tv.subVectors(r.gp[b + s], r.gp[a + s]).applyQuaternion(tq.copy(r.gq.hips).invert()); return Math.atan2(tv.z, Math.max(-tv.y, .05)); };
const lead = f => (r, pq) => { const a = f(swing(r, 'L'), swing(r, 'R'), r); axis.set(1, 0, 0).applyQuaternion(pq); return lq.setFromAxisAngle(axis, -a); };
const shin = (r, s) => swing(r, s, 'shin', 'foot'), whole = (r, s) => swing(r, s, 'leg', 'foot');
// 脚の太さ(ズボンや板金ごと): もも・ひざ・足首。すそを押しのける形に使う。形ごとに一度だけ測る
function girth(g, J) {
  if (g.userData.leg) return g.userData.leg; const P = g.attributes.position.array, B = g.attributes.skinIndex.array, W = g.attributes.skinWeight.array, L = [[], [], []], d = new THREE.Vector3(), v = new THREE.Vector3();
  for (const [b, a, e] of [[15, J.legL, J.shinL], [16, J.shinL, J.footL]]) { d.subVectors(e, a); const n = d.lengthSq(); for (let i = 0; i < B.length / 4; i++) { let w = 0; for (let k = 0; k < 4; k++) if (B[i * 4 + k] === b) w += W[i * 4 + k]; if (w < 190) continue; v.set(P[i * 3] - a.x, P[i * 3 + 1] - a.y, P[i * 3 + 2] - a.z); const q = v.dot(d) / n; if (q < .08 || q > 1) continue; const r = v.addScaledVector(d, -q).length(); if (b === 15) q < .5 ? L[0].push(r) : q > .7 && L[1].push(r); else q < .25 ? L[1].push(r) : q > .5 && L[2].push(r); } }
  return g.userData.leg = L.map((l, i) => l.length > 20 ? l.sort((a, b) => a - b)[l.length * .9 | 0] + .004 : [.092, .074, .066][i]);
}
const LEGS = LEG.map(q => [...q, 0]);          // lead: 太ももに従う向き。長いすその服では、腰からひざまで up(無ければ lead)、ひざから下は low(すねの向き)に従う
const CHAINS = [
  { bones: ['skF1', 'skF2'], par: 'hips', k: 5, d: 7, g: .9, tip: .34, hit: LEGS, lead: lead((l, r) => Math.max(l, r, 0) * .92), low: lead((l, r, g) => (Math.max(shin(g, 'L'), 0) + Math.max(shin(g, 'R'), 0)) * .5), push: 1 }, { bones: ['skB1', 'skB2'], par: 'hips', k: 4, d: 6, g: .9, tip: .34, hit: LEGS, lead: lead((l, r) => Math.min(l, r, 0) * .92), up: lead((l, r, g) => (Math.min(l, r, 0) + Math.min(whole(g, 'L'), whole(g, 'R'), 0)) * .5), low: lead((l, r, g) => Math.min(shin(g, 'L'), shin(g, 'R'), 0) * .6), push: -1 },
  { bones: ['skL1', 'skL2'], par: 'hips', k: 5, d: 7, g: .9, tip: .34, hit: LEGS, lead: lead(l => l * .75), up: lead((l, r, g) => l * .45 + whole(g, 'L') * .35), low: lead((l, r, g) => shin(g, 'L') * .5) }, { bones: ['skR1', 'skR2'], par: 'hips', k: 5, d: 7, g: .9, tip: .34, hit: LEGS, lead: lead((l, r) => r * .75), up: lead((l, r, g) => r * .45 + whole(g, 'R') * .35), low: lead((l, r, g) => shin(g, 'R') * .5) },
  ...['L', 'M', 'R'].map(s => ({ bones: ['cp' + s + 1, 'cp' + s + 2, 'cp' + s + 3], par: 'chest', k: .9, d: 3.2, g: 1, w: 1.1, tip: .52, hit: [['hips', 'chest', .165, 1], ...LEG.map(q => [...q, .92])] })),
  { bones: ['hrB1', 'hrB2', 'hrB3'], par: 'head', k: 4.5, d: 5, g: .55, w: .5, tip: .16, hit: [['chest', 'neck', .125]] }, { bones: ['hrL1', 'hrL2'], par: 'head', k: 6, d: 6, g: .5, w: .4, tip: .14, hit: [['chest', 'neck', .125]] }, { bones: ['hrR1', 'hrR2'], par: 'head', k: 6, d: 6, g: .5, w: .4, tip: .14, hit: [['chest', 'neck', .125]] },
];
// しまった武器の置き場所: [骨, 位置, 回転(度)]
const HOLSTER = { sword: ['hips', [.165, .02, .02], [118, 14, 0]], great: ['chest', [.20, .30, -.17], [122, -34, 0]], dagger: ['hips', [-.11, .03, -.13], [70, 96, 0]], staff: ['chest', [-.08, -.02, -.165], [-70, -24, 0]], bow: ['chest', [.02, .04, -.165], [-62, 28, 0]] };
const REST_OF = { sword: 'hang', dagger: 'hang', great: 'plant', staff: 'pole' }, CARRY = { axe: 'shoulder' };          // 武器を手に、戦わずに立つ姿
export const STANCE_OF = { sword: 'sword', great: 'great', dagger: 'dagger', staff: 'staff', bow: 'bow' };

const UP = new Uint8Array(N); for (const [k, c] of [['s', 3], ['c', 3], ['n', 3], ['d', 3], ['R', 6], ['Rw', 4], ['L', 6], ['Lw', 4], ['cu', 2], ['two', 2], ['look', 1], ['ix', 2]]) for (let i = 0; i < c; i++) UP[P[k] + i] = 1;
const tg = new Float32Array(N), ac = new Float32Array(N), lo = new Float32Array(N), D = Math.PI / 180;

export class Person {
  constructor(spec) {
    this.spec = spec; const k = this.kind = spec.kind || 'A', H = lib.info.H[k], all = bodyParts(spec).filter(n => lib.part.has(n)), hide = all.flatMap(n => lib.part.get(n).meta?.hide || []), names = hide.length ? all.filter(n => !hide.some(h => n.startsWith(h + '_'))) : all, Z = spec.toon, key = (Z ? 't' : '') + k + ':' + names.join('+'), M = names.map(n => lib.part.get(n)), cut = M.map(m => m.meta?.cut).find(Boolean), tuck = M.map(m => m.meta?.tuck).find(Boolean), F = !hide.includes('face') && lib.part.get(faceOf(spec)), g = (this.shelf = lend(lib.geo, key, () => { const g = merge(M.map((m, i) => Z && HAT[names[i]] ? fit(m, HAT[names[i]], H) : m.meta?.local ? { m, off: H, cut: names[i].startsWith('hair_') && cut, tuck: names[i].startsWith('hair_') && tuck } : m), true, !!F); if (Z) uncollar(g, H); return g.attributes.aTan ? splitIndex(g, lib.info.skels[k], lib.info.grip[k], k) : g; })).g;
    const meta = M.map(m => m.meta?.pal).find(p => p && p.main) || {}, P0 = { ...meta, ...(spec.pal || {}) }, rich = this.rich = !!g.attributes.aTan; this.look = rich ? new CharaLook(P0, { outline: spec.outline }) : new Look(P0, { hair: 1, outline: spec.outline }); if (!rich) this.look.u.uHead.value.fromArray(H); else { const ir = spec.iris || IRIS[spec.age]; if (ir) ir.forEach((h, i) => this.look.u.uIris.value[i].copy(hex(h))); if (spec.lash) this.look.u.uLine.value.copy(hex(spec.lash)); }
    const u = this.look.u; if (rich && M.some(m => m.meta?.veil)) u.uOver.value = 0;          // hide: 面頬の兜は、髪も顔もしまう。veil: 目かくしの下の眉とまつ毛は透かさない
    if (rich) { const hs = M.find((m, i) => m.shade && names[i].startsWith('hair_')); if (hs && !cut) { u.uHairT.value = hs.shade; u.uHairS.value = 1; } const fo = M.find(m => m.fold); if (fo) { u.uFoldT.value = fo.fold; u.uFoldP.value.set(...fo.foldP, spec.fold ?? 1); } if (spec.tip) { u.uHairTip.value.copy(hex(spec.tip)); u.uHairX.value.x = spec.tipK ?? 1; } if (spec.browC) u.uBrowC.value.copy(hex(spec.browC)); { const c = all.find(n => COLLAR[n]); if (c) u.uCollar.value = COLLAR[c]; } if (F) { const t = /^face_([a-z]+)_/.exec(faceOf(spec))?.[1], m = PAINT[t] || PAINT.boy, b = spec.blush ?? 1; u.uMouth.value.set(F.eye.m[0], F.eye.m[1], m[0] * (.35 + .65 * b), m[1] * b); u.uEyeC.value.set(F.eye.c[0], F.eye.c[1], m[2], m[3]); } if (spec.stone) { u.uStone.value = 1; u.uHairX.value.w = 0; } } this.base = { tilt: spec.tilt || 0, bh: spec.browH || 0, ba: spec.browA ?? (spec.kind === 'B' ? -.2 : 0), wr: spec.wrinkle || 0, scar: spec.scar || 0, dead: spec.dead || 0, blush: spec.blush ?? 1, lip: spec.lip || 0, pupil: spec.pupil || 1 };
    const S0 = lib.info.skels[k], long = M.some(m => m.meta?.long), kneeY = long && S0.find(b => b[0] === 'shinL')[2][1], bones = makeBones(long ? S0.map(b => /^sk[FBLR]2$/.test(b[0]) ? [b[0], b[1], [b[2][0], kneeY, b[2][2]]] : b) : S0);          // 長いすその服は、布の二つ目の関節をひざに置く(仕立ての側の form.py の wk と対)
    this.group = new THREE.Group(); this.inner = new THREE.Group(); this.group.add(this.inner); this.inner.add(bones[0]); this.inner.updateMatrixWorld(true); const sk = new THREE.Skeleton(bones), I = new THREE.Matrix4();
    this.meshes = [0, 1].map(o => { const m = new THREE.SkinnedMesh(g, this.look.material(!!o)); if (!o) m.layers.enable(1); m.frustumCulled = false; this.inner.add(m); m.bind(sk, I); return m; }); this.outline = this.meshes[1]; this.mats = this.meshes.map(m => m.material);
    if (F) { const hb = bones.find(b => b.name === 'head'), J = lib.info.skels[k].find(b => b[0] === 'head')[2]; this.fm = new FaceMesh(F, this.look, new THREE.Vector3(H[0] - J[0], H[1] - J[1], H[2] - J[2]), names.some(n => n.startsWith('hair_') && n !== 'hair_bald')); for (const m of this.fm.meshes) hb.add(m); }
    if (Z) { const hb = bones.find(b => b.name === 'head'), nb = bones.find(b => b.name === 'neck'), S = lib.info.skels[k], J = S.find(b => b[0] === 'head')[2], N = S.find(b => b[0] === 'neck')[2], hat = names.filter(n => HAT[n]).map(n => HAT[n][3])[0]; this.th = new ToonHead(lib.part.get('tface_' + Z.face), lib.part.get('thair_' + Z.hair), u, { skin: P0.skin, hair: P0.hair, iris: spec.iris || IRIS.man, brow: spec.browC }, new THREE.Vector3(H[0] - J[0], H[1] - J[1], H[2] - J[2] - .012), { hat }); hb.add(this.th.root); this.neckB = nb; const q = (spec.headScale || 1) * (HEAD_K[k] || 1); this.neckRest = new THREE.Matrix4().makeTranslation(J[0] - N[0], J[1] - N[1], J[2] - N[2]).scale(tv.set(q, q, q)).multiply(new THREE.Matrix4().compose(this.th.root.position, this.th.root.quaternion, this.th.root.scale)); }
    this.rig = new HumanRig(bones, lib.info, k); if (rich) { const J = this.rig.J, G = girth(g, J); ['legL', 'shinL', 'footL'].forEach((n, i) => u.uLeg.value[i].set(J[n].x, J[n].y, J[n].z, G[i])); ['armL', 'foreL'].forEach((n, i) => u.uArm.value[i].set(J[n].x, J[n].y, J[n].z, ARM_R[k] * (i ? .9 : 1))); } const has = new Set(); const si = g.attributes.skinIndex.array, sw = g.attributes.skinWeight.array; for (let i = 0; i < si.length; i++) if (sw[i]) has.add(si[i]); const used = n => { const i = bones.findIndex(b => b.name === n); return has.has(i); };
    this.springs = new Springs(this.rig, CHAINS.filter(c => c.bones.some(used)), long);
    this.scale = spec.scale || 1; this.group.scale.setScalar(this.scale); { const q = (spec.headScale || 1) * (HEAD_K[k] || 1); if (q !== 1) this.rig.b.head.scale.setScalar(q); if (rich) u.uHeadC.value.set(H[0], H[1], H[2], F ? q : 0); }
    this.height = (this.rig.J.head.y + .17) * this.scale; this.radius = .32 * this.scale; this.hgt = this.rig.h * this.scale;
    this.out = stance(spec.stance || 'relax').slice(); this.off = new Float32Array(N); this.offT = 1; this.offD = .2; this.jump = 0; this.ph = Math.random(); this.t = Math.random() * 10; this.idle = spec.idle || 'relax'; this.combat = false; this.a = null; this.heading = 0; this.pitch = 0; this.speed = 0; this.dir = 0; this.bank = 0; this.rate = 1; this.spinY = 0; this.tum = 0; this.air = 0;
    this.face = 'neutral'; this.fc = FACE.neutral.slice(); this.blink = Math.random() * 4; this.talking = 0; this.mouth = 0; this.gaze = [0, 0]; this.lookPos = null; this.foot = { drop: 0, L: { y: 0, rx: 0, rz: 0, w: 0 }, R: { y: 0, rx: 0, rz: 0, w: 0 } }; this.events = [];
    if (spec.ghost) this.ghost(spec.ghost); this.held = { R: null, L: null }; if (spec.weapon) this.setWeapon(spec.weapon); if (spec.shield) this.setShield(spec.shield); this.sheathed = false; if (spec.sheathed) this.sheath(true, true); this.flash = 0;
  }
  ghost(c) { this.look.u.uGhost.value.set(...c); }
  // 見え方: ink=墨の思い出(k 濃さ) paper=白く消えかけ(k 残り) spirit=面影(k 濃さ)。引数なしで元へ
  setGhost(k = 1, mode) { const g = this.look.u.uGhost.value, d = this.look.u.uDiss; if (!mode || (mode === 'paper' && k >= 1)) { const b = this.spec.ghost; b ? g.set(...b) : g.set(0, 0, 0, 0); d.value = 0; return; } if (mode === 'ink') g.set(.11, .085, .16, k); else if (mode === 'spirit') g.set(.95, .82, 1.25, k); else { g.set(1.3, 1.24, 1.16, Math.min(1, 1 - k)); d.value = k < .35 ? (1 - k / .35) * .95 : 0; } }
  // ---- 持ち物 ----
  item(id) { const g = lib.weapon(id); if (!g) return null; const o = new THREE.Group(), lk = new Look(g.userData.pal || {}, { outline: .0022 }); lk.u.uDiss = this.look.u.uDiss; lk.u.uKeep = this.look.u.uKeep; lk.u.uAlpha = this.look.u.uAlpha; lk.u.uGhost = this.look.u.uGhost; for (const q of [0, 1]) { const m = new THREE.Mesh(g, lk.material(!!q)); if (!q) m.layers.enable(1); m.frustumCulled = false; o.add(m); } o.userData = { ...g.userData, id, look: lk }; return o; }
  attach(o, s, flip) { const A = this.rig.A[s], b = this.rig.b['hand' + s]; const m = new THREE.Matrix4().makeBasis(tv.copy(A.d).cross(A.w).clone(), A.d, A.w); o.position.copy(A.off); o.quaternion.setFromRotationMatrix(m); if (flip) o.quaternion.multiply(flip); b.add(o); }
  setWeapon(id) { if (this.wp) { this.wp.removeFromParent(); this.wp = null; } if (this.string) { this.string.removeFromParent(); this.string = null; } this.wid = id; const o = id && this.item(id); if (!o) { this.wkind = 'fist'; return; } this.wp = o; this.wkind = o.userData.kind; this.wlen = o.userData.len || 1; if (this.wkind === 'bow') this.mkString(o); this.slide = 0; if (this.wkind === 'staff') { const g = o.children[0].geometry; g.boundingBox || g.computeBoundingBox(); this.butt = -g.boundingBox.min.z; } this.sheathed ? this.holster() : this.attach(o, this.wkind === 'bow' ? 'L' : 'R'); }
  mkString(o) { const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(9), 3)); this.string = new THREE.Line(g, new THREE.LineBasicMaterial({ color: 0xe8e0cc })); this.string.frustumCulled = false; o.add(this.string); const ar = this.item('arrow'); this.nock = ar; if (ar) { ar.visible = false; o.add(ar); } this.setString(null); }
  setString(h) { if (!this.string) return; const [y, z] = this.wp.userData.tip, a = this.string.geometry.attributes.position; a.setXYZ(0, 0, y, z); h ? a.setXYZ(1, h.x, h.y, h.z) : a.setXYZ(1, 0, y, 0); a.setXYZ(2, 0, y, -z); a.needsUpdate = true; }
  // 盾。構えでは前腕と直角に立てて前へ、ふだんは腕にそわせて体のわきに下げる(横倒しのままだと、腕の板金が突きぬける)
  setShield(id) {
    this.sh?.removeFromParent(); const o = id && this.item(id); this.sh = o; if (!o) return; const A = this.rig.A.L, J = this.rig.J, f = tv.subVectors(J.handL, J.foreL).normalize().clone(), z = A.p.clone().negate(); z.addScaledVector(f, -z.dot(f)).normalize(); const big = id === 'shield_tower', wide = this.kind === 'C' ? .048 : .018;
    this.shAt = [[f.clone().negate(), .24, .085 + wide * 1.35, 0, big ? 3 : 1.5, 0], [A.w, .20, .075 + wide + (big ? .046 : 0), big ? -.13 : -.075, big ? -8 : 0, -10]].map(([up, a, b, c, rx, ry]) => { const y = up.clone().addScaledVector(z, -up.dot(z)).normalize(), x = new THREE.Vector3().crossVectors(y, z); return [new THREE.Quaternion().setFromRotationMatrix(new THREE.Matrix4().makeBasis(x, y, z)).multiply(new THREE.Quaternion().setFromEuler(new THREE.Euler(rx * D, ry * D, 0))), f.clone().multiplyScalar(a).addScaledVector(z, b).addScaledVector(y, c)]; }); this.shK = -1; this.rig.b.foreL.add(o); this.shieldUpdate(9);
  }
  // 立てた杖や槍: 石突きが地面につくまで、にぎる所を上へずらす。戦う時は元のにぎりに戻す
  poleUpdate(dt) { const R = this.rig, y = R.wW.y, s = !this.combat && y > .85 ? clamp(R.wG.y / y - this.butt, 0, .55) : 0; if (Math.abs(s - this.slide) < .001 && this.slid) return; this.slid = 1; this.slide = Math.abs(s - this.slide) < .002 ? s : damp(this.slide, s, 10, dt); this.wp.position.copy(R.A.R.off).addScaledVector(R.A.R.w, -this.slide); }
  shieldUpdate(dt) { const on = this.combat || /^(guard|bash)$/.test(this.a?.c.name || '') ? 1 : 0; if (this.shK === on) return; const k = this.shK = this.shK < 0 || Math.abs(on - this.shK) < .004 ? on : damp(this.shK, on, 9, dt), [r, g] = this.shAt; this.sh.quaternion.slerpQuaternions(r[0], g[0], k); this.sh.position.lerpVectors(r[1], g[1], k); }
  holster() { const h = HOLSTER[this.wkind]; if (!h || !this.wp) return; this.wp.position.set(...h[1]); this.wp.rotation.set(...h[2].map(x => x * D)); this.rig.b[h[0]].add(this.wp); }
  sheath(on, now) { if (this.sheathed === on) return; this.sheathed = on; const go = () => { if (!this.wp) return; this.sheathed ? this.holster() : this.attach(this.wp, this.wkind === 'bow' ? 'L' : 'R'); }; if (now || !this.wp) go(); else { if (!this.a) this.act('sheath', { keep: 1 }); this.swap = [.2, go]; } this.jump = .25; }
  stanceName() { return this.combat && !this.sheathed ? (this.spec.fight || (this.sh && this.wkind === 'sword' ? 'shield' : STANCE_OF[this.wkind]) || 'fist') : this.combat ? (this.spec.fight || 'fist') : this.wp && !this.sheathed ? CARRY[this.wid] || (this.wkind === 'great' && this.walk ? 'drag' : REST_OF[this.wkind]) || this.idle : this.idle; }
  setCombat(on) { if (this.combat === on) return; this.combat = on; this.jump = .28; }
  // ---- 動作 ----
  act(name, o = {}) { if (!ACT[name]) return null; const w = this.wp && !this.sheathed && this.wkind !== 'bow'; if (w) name = ACT[name].armed?.[this.wkind] || name; const A = ACT[name], c = clip(name, this.stanceName(), w && A.up && !A.rh ? (this.sh ? 2 : 1) : 0), p = this.a, low = p?.base || (p?.c.low && p.t > p.c.d * .6), base = c.up && !this.combat && (p?.base || (p?.c.low && p.c)) || null; this.a = { c, t: o.at ?? (low && c.low ? c.d : 0), sp: o.speed || 1, o, done: 0, base }; this.jump = o.fade ?? (c.up ? .24 : low ? (c.low ? .55 : .36) : c.full ? .10 : .09); this.events.length = 0; return c; }
  stop(fade = this.a?.c.low || this.a?.base ? .38 : .2) { if (this.a) { this.a = null; this.jump = fade; } }
  get acting() { return this.a && !this.a.c.up && !(this.a.c.stay && this.a.t >= this.a.c.d) ? this.a.c.name : null; }
  // ---- 毎フレーム ---- m: { vx, vz, air, ground(x,z), wind }
  update(dt, m = {}) {
    dt *= this.rate; this.t += dt; const G = this.group, vx = m.vx || 0, vz = m.vz || 0, hd = G.rotation.y, tr = wrapPi(hd - this.heading) / Math.max(dt, 1e-3); this.heading = hd; let v = hyp(vx, vz) / this.scale, dir = v > .05 ? wrapPi(Math.atan2(vx, vz) - hd) : this.dir;
    const turn = Math.min(Math.abs(tr) * .22, .9); let vv = v; if (v < .25 && turn > .12 && !this.a) { vv = turn; dir = 0; } this.speed = damp(this.speed, vv, vv > this.speed ? 12 : 9, dt); this.dir += wrapPi(dir - this.dir) * (1 - Math.exp(-12 * dt)); this.dir = wrapPi(this.dir); this.bank = damp(this.bank, clamp(-tr * v * .55, -14, 14), 6, dt); this.air = damp(this.air, m.air ? 1 : 0, 16, dt);
    if (this.wkind === 'great') { const w = this.speed > (this.walk ? .12 : .3); if (w !== !!this.walk) { this.walk = w; if (!this.combat) this.jump = .3; } } const sn = this.stanceName(), S = stance(sn), a = this.a; tg.set(S); const h = this.rig.h;
    if (this.speed > .02) { this.ph = (this.ph + dt / cycle(this.speed, h)) % 1; const armed = this.combat && !this.sheathed; gait(tg, S, this.ph, this.speed, this.dir, h, armed ? (this.wkind === 'staff' || this.wkind === 'bow' ? .35 : this.wkind === 'great' ? .05 : .55) : this.spec.carry ? .1 : 1, 0, this.bank); if (tg[P.two] > 0 && this.wkind !== 'great') tg[P.two] = 0; if (this.sh) for (let i = P.L; i < P.L + 6; i++) tg[i] = lerp(S[i], tg[i], armed ? .35 : .22); }          // 盾の腕は、あまり振らない
    let spin = 0, tum = 0; this.flat = 0;
    if (a) {
      const c = a.c, pt = a.t; a.t += dt * a.sp; if (c.loop && a.t >= c.d) a.t %= c.d; const t = Math.min(a.t, c.d); sample(c, t, ac); const still = 1 - sat((this.speed - .15) / .5);
      if (c.up && a.base) {          // 腰かけたまま・膝をついたままの身ぶり: 腰と脚はそのまま、背から上は足し合わせ、使う腕だけを動かす
        sample(a.base, a.base.d, lo); const w = Math.min(smooth(t / .3), c.stay || c.loop ? 1 : smooth((c.d - t) / .45)), arm = (p, q) => { for (let i = p; i < p + 10; i++) tg[i] = lerp(lo[i], ac[i], w); for (const k of [P.cu + q, P.ix + q]) tg[k] = lerp(lo[k], ac[k], w); };
        tg.set(lo); for (let i = P.s; i < P.R; i++) tg[i] += ac[i] - S[i]; if (c.uR) arm(P.R, 0); if (c.uL) arm(P.L, 1); if (c.uR || c.uL) tg[P.two] *= 1 - w;
      } else if (c.up) { for (let i = 0; i < N; i++) if (UP[i]) tg[i] = ac[i]; for (let i = P.h; i < P.h + 3; i++) tg[i] = lerp(tg[i], ac[i], still); for (let i = P.H; i < P.H + 3; i++) tg[i] = lerp(tg[i], ac[i], still); } else tg.set(ac);
      if (c.spin) for (const [t0, t1, n] of c.spin) spin += TAU * n * smooth((t - t0) / (t1 - t0)) * (t >= t1 ? 0 : 1); if (c.tumble) { const [t0, t1] = c.tumble; if (t > t0 && t < t1) tum = TAU * smooth((t - t0) / (t1 - t0)); } if (c.flat && t > .2) this.flat = 1;
      if (a.t >= c.d && !c.stay && !c.loop) { this.a = a.base ? { c: a.base, t: a.base.d, sp: 1, o: {}, done: 0 } : null; this.jump = .16; a.o.end?.(); }
    }
    if (this.sh) {          // 盾の腕: 斬るあいだも、盾は体の前に残す。柄に左手はそえない
      tg[P.two] = 0; const n = a?.c.name; if (a?.c.hit && n !== 'bash') { const L = stance('shield'); for (let i = P.L; i < P.L + 10; i++) tg[i] = lerp(tg[i], L[i], .8); } else if (n === 'guard') { const R = stance('shield'); tg[P.L + 2] += .12; for (let i = P.R; i < P.R + 10; i++) tg[i] = lerp(tg[i], R[i], .9); } else if (!a && !this.combat) tg[P.L + 1] += .10;
    }
    this.spinY = spin; this.tum = tum;
    // 呼吸とわずかな揺れ
    const br = Math.sin(this.t * (this.combat ? 2.6 : 1.55)), q = 1 - sat(this.speed / 2); tg[P.c] += br * .016 * q; tg[P.d] -= br * .009 * q; tg[P.R + 4] += (br * .5 + .5) * .035 * q; tg[P.L + 4] += (br * .5 + .5) * .035 * q; if (!a) { const w = Math.sin(this.t * .43 + 1.3); tg[P.h] += w * .010 * q; tg[P.H + 2] += w * .010 * q; tg[P.d + 1] += Math.sin(this.t * .31) * .05 * q; if (this.combat) { tg[P.h + 1] += Math.sin(this.t * 3.1) * .006 * q; } }
    if (this.jolt > .001) { const j = this.jolt; this.jolt *= Math.exp(-13 * dt); tg[P.c] -= j * .5 * this.joltD[1]; tg[P.c + 2] += j * .45 * this.joltD[0]; tg[P.d] += j * .35; tg[P.h + 2] -= j * .06 * this.joltD[1]; tg[P.H + 1] += j * .25 * this.joltD[0]; }
    // つなぎ目は差を引きずって消す
    const O = this.out; if (this.jump) { for (let i = 0; i < N; i++) this.off[i] = O[i] - tg[i]; this.offT = 0; this.offD = this.jump; this.jump = 0; }
    if (this.offT < this.offD) { this.offT += dt; const w = 1 - smooth(this.offT / this.offD); for (let i = 0; i < N; i++) O[i] = tg[i] + this.off[i] * w; } else O.set(tg);
    if (this.wp && !this.sheathed) { const i = this.wkind === 'bow' ? 1 : 0; O[P.cu + i] = Math.max(O[P.cu + i], .9); O[P.ix + i] = 0; }          // 身ぶりのあいだも、武器は握ったまま
    this.lookUpdate(dt); this.ground(m, dt); this.inner.rotation.set(0, spin, 0); this.inner.position.set(0, 0, 0); if (tum) { const cy = .52 * h; tq.setFromAxisAngle(axis.set(1, 0, 0), tum); this.inner.quaternion.copy(tq); this.inner.position.set(0, cy, 0).sub(tv.set(0, cy, 0).applyQuaternion(tq)); this.inner.position.y += Math.sin(tum / 2) * -.12; }
    { const R = this.rig, w = this.wp && !this.sheathed && this.wkind !== 'bow' && !m.air && !tum; R.wlen = w ? this.wlen * (this.wkind === 'staff' ? .58 : .96) : 0; R.dig = a?.c.dig ?? a?.base?.dig ?? STANCE[sn]?.dig ?? .05; R.floor = w && m.ground && !this.lod ? (this.floorFn ??= (x, z) => { const p = this.group.position, r = this.group.rotation.y + this.spinY, s = Math.sin(r), c = Math.cos(r), k = this.scale; return clamp((this.groundFn(p.x + (x * c + z * s) * k, p.z + (z * c - x * s) * k) - p.y) / k, -.6, .6); }) : null; this.groundFn = m.ground; }
    this.rig.solve(O, this.foot); if (this.sh) this.shieldUpdate(dt); if (this.wkind === 'staff' && this.wp && !this.sheathed) this.poleUpdate(dt); if (this.swap && (this.swap[0] -= dt) <= 0) { const f = this.swap[1]; this.swap = null; f(); }
    if (this.string && !this.sheathed) this.bowUpdate(a); G.updateMatrixWorld(true); if (this.lod < 2) this.springs.update(dt, this.inner, m.wind); if (this.lod < 2) { this.faceUpdate(dt); for (const c of this.springs.C) c.B[0].updateMatrixWorld(true); }
    if (this.rich) { this.look.u.uBase.value.set(G.position.x, G.position.y, G.position.z, this.height); this.fm?.aim(); if (this.th) { this.group.updateMatrixWorld(); this.th.aim(this.neckB, this.neckRest); this.th.sway(dt); } }
    if (this.flash > 0) { this.flash = Math.max(0, this.flash - dt * 6); const f = this.look.u.uFlash.value; f.w = this.flash * .85; }
  }
  lookUpdate(dt) {
    const L = this.rig.lookQ; let y = 0, p = 0; if (this.lookPos) { this.group.updateMatrixWorld(); tv.copy(this.lookPos); this.group.worldToLocal(tv); tv.sub(this.rig.gp.head.lengthSq() ? this.rig.gp.head : this.rig.J.head); const yaw = Math.atan2(tv.x, tv.z), hd = hyp(tv.x, tv.z); if (Math.abs(yaw) < 2.1) { y = clamp(yaw, -1.15, 1.15); p = clamp(-Math.atan2(tv.y, hd), -.6, .6); } }
    L[0] = damp(L[0], y, 6, dt); L[1] = damp(L[1], p, 6, dt); this.gaze[0] = damp(this.gaze[0], clamp((y - L[0]) * 2.2, -1, 1), 14, dt); this.gaze[1] = damp(this.gaze[1], clamp((L[1] - p) * 2, -1, 1), 14, dt);
  }
  // 足を地面の高さにそろえる。台のふちや崖で片足が宙に出たら(34cm より低い)、追わずに体の高さに置く(追うと、しゃがみこむ)
  ground(m, dt) {
    const F = this.foot; if (!m.ground || m.air || this.lod > 0) { F.L.y = F.R.y = 0; F.L.w = F.R.w = 0; F.drop = damp(F.drop, 0, 10, dt); return; } const G = this.group, y0 = G.position.y, s = Math.sin(G.rotation.y), c = Math.cos(G.rotation.y); let dr = 0;
    for (const k of ['L', 'R']) { const i = P['f' + k], sd = k === 'L' ? 1 : -1, lx = ((this.rig.J['foot' + k].x) + this.out[i] * this.rig.h * sd) * this.scale, lz = (this.rig.J['foot' + k].z + this.out[i + 2] * this.rig.h) * this.scale, x = G.position.x + lx * c + lz * s, z = G.position.z - lx * s + lz * c, e = .16; const gy = (m.ground(x, z) - y0) / this.scale, y = gy < -.34 ? 0 : clamp(gy, -.34, .5), fz = (m.ground(x + s * e, z + c * e) - m.ground(x - s * e, z - c * e)) / (2 * e), fx = (m.ground(x + c * e, z - s * e) - m.ground(x - c * e, z + s * e)) / (2 * e); const f = F[k]; f.y = damp(f.y, y, 22, dt); f.rx = damp(f.rx, -Math.atan(clamp(fz, -.9, .9)), 16, dt); f.rz = damp(f.rz, Math.atan(clamp(fx, -.7, .7)), 16, dt); f.w = sat(1 - this.out[i + 1] * 5); dr = Math.min(dr, f.y); }
    F.drop = damp(F.drop, dr, 14, dt);
  }
  bowUpdate(a) {
    const dr = a && a.c.draw, w = this.wp, on = dr && a.t > dr[0] && a.t < dr[1]; if (this.nock) this.nock.visible = !!on; if (!on) { this.setString(null); return; } const A = this.rig.A, hR = tv.copy(A.R.off).applyQuaternion(this.rig.gq.handR).add(this.rig.gp.handR); tq.copy(this.rig.gq.handL).multiply(w.quaternion); const o = axis.copy(w.position).applyQuaternion(this.rig.gq.handL).add(this.rig.gp.handL); hR.sub(o).applyQuaternion(tq.invert()); hR.x *= .3; const k = Math.min(1, (a.t - dr[0]) / .06); hR.y = lerp(w.userData.tip[0], Math.min(hR.y, w.userData.tip[0]), k); this.setString(hR); if (this.nock) { this.nock.position.set(hR.x, hR.y + .36, hR.z * .5); this.nock.quaternion.setFromUnitVectors(ZZ, YY); }
  }
  faceUpdate(dt) {
    const f = FACE[this.face] || FACE.neutral, c = this.fc, u = this.look.u, B = this.base; for (let i = 0; i < 9; i++) c[i] = damp(c[i], f[i], 11, dt); c[9] = damp(c[9] || 0, f[9] || 0, f[9] ? 1.6 : 3, dt); this.blink -= dt; if (this.blink < -.13) this.blink = 1.6 + Math.random() * 4; const bl = this.blink < 0 ? Math.abs(1 + this.blink / .065) : 1; const op = Math.min(c[0], 1.2) * (c[0] > .1 ? bl : 1);
    if (this.talking > 0) { this.mouthT = (this.mouthT || 0) - dt; if (this.mouthT <= 0) { this.mouthT = .06 + Math.random() * .07; this.mouthG = Math.random() < .22 ? .05 : .25 + Math.random() * .65; } this.mouth = damp(this.mouth, this.mouthG, 26, dt); } else this.mouth = damp(this.mouth, 0, 16, dt);
    if (this.th) { const g = this.gaze; this.th.set(this.face, f[0] > .1 ? 1 - bl : 0, this.talking > 0 || this.mouth > .05 ? this.mouth : 0, g, dt); return; }
    if (!this.fm) return; u.uTear.value = c[9]; const w = W9; for (let i = 0; i < 9; i++) w[i] = c[i]; w[0] = op; w[7] = Math.max(c[7], this.mouth * (1 - c[7] * .5)); const L = this.wink === 'L', R = this.wink === 'R'; OPT.lidL = L ? 0 : 1; OPT.lidR = R ? 0 : 1; OPT.winkL = L ? 1 : 0; OPT.winkR = R ? 1 : 0; OPT.tilt = B.tilt; OPT.bh = B.bh; OPT.ba = B.ba; this.fm.set(weights(w, OPT));
    u.uLids.value.x = Math.min(1, op); u.uGaze.value.set(this.gaze[0], this.gaze[1], B.pupil * (c[0] > 1.05 ? .84 : 1), B.dead); u.uMakeup.value.set(c[8] * B.blush, B.wr, B.scar, B.lip);
  }
  hit(dx, dz, k = 1) { const s = Math.sin(this.group.rotation.y), c = Math.cos(this.group.rotation.y); this.jolt = Math.min(1, .55 * k); this.joltD = [dx * c - dz * s, -(dx * s + dz * c)]; this.flash = 1; }
  setFlash(r, g, b) { this.look.u.uFlash.value.set(r, g, b, 0); }
  // 骨や武器の位置(世界座標)
  point(name, o) { if (name === 'tip' || name === 'base') { if (!this.wp) return o.setFromMatrixPosition(this.rig.b.handR.matrixWorld); return o.set(0, 0, name === 'tip' ? this.wlen * (this.wkind === 'staff' ? .58 : .96) : .10).applyMatrix4(this.wp.matrixWorld); } if (name === 'center') name = 'chest'; const b = this.rig.b[name]; return o.setFromMatrixPosition(b ? b.matrixWorld : this.group.matrixWorld); }
  set lod(v) { if (this._lod === v) return; this._lod = v; this.outline.visible = v < 1; this.th?.outline(v < 1); if (this.fm) this.fm.outline.visible = v < 1; } get lod() { return this._lod || 0; }
  dispose() { if (!this.shelf) return; this.group.removeFromParent(); this.fm?.dispose(); this.th?.dispose(); for (const m of this.mats) m.dispose(); this.meshes[0].skeleton.dispose(); giveBack(this.shelf); this.shelf = null; }
}
const W9 = new Array(10).fill(0), OPT = {}, HEAD_K = { A: 1.07, B: 1.09, C: 1.05 }, ARM_R = { A: .082, B: .070, C: .102, ha: .082, hc: .102, fal: .070, fay: .070 };       // 頭は少し大きめに見せる。ARM_R: 肩掛けを押しだす上腕の太さ(袖もふくめて)
const smooth = x => { x = sat(x); return x * x * x * (x * (x * 6 - 15) + 10); }, ZZ = new THREE.Vector3(0, 0, 1), YY = new THREE.Vector3(0, 1, 0);
Person.Look_ = Look; Person.prototype.jolt = 0; Person.prototype.joltD = [0, 0];
