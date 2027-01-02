// 描く仕掛け(GPU のプログラム)を、使うより先にそろえる。
// 初めて出る物のところで画が引っかかるのを防ぐ。見本の材質は捨てないので、人や魔物が出たり消えたりするたびに作り直すことも起きない
import * as THREE from 'three';
import { Look } from './materials.js';
import { CharaLook } from './chara.js';
import { ToonLook } from './toon.js';
import { TOONS } from '../data/cast.js';
import { archMaterial, leafMaterial, shaftMaterial, lakeMaterial, mirrorMaterial, smokeMaterial } from './arch.js';
import { fxMaterials } from './fx.js';

// 作中で使う材質の見本。新しい種類の材質を足したら、ここにも足す(足りないと test/play.mjs が知らせる)
function samples() {
  const S = new THREE.Scene(), g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(9), 3)); const put = (m, Kind = THREE.Mesh) => S.add(new Kind(g, m));
  const body = new Look(), folk = new Look({}, { hair: 1 }), thing = new Look({}, { double: 1 }); for (const line of [false, true]) { put(body.material(line), THREE.SkinnedMesh); put(folk.material(line), THREE.SkinnedMesh); put(body.material(line)); } put(thing.material(false));
  const who = new CharaLook(); for (const line of [false, true]) { put(who.material(line), THREE.SkinnedMesh); put(who.faceMaterial(line)); }
  if (TOONS.on) { const t = new ToonLook(who.u, { hair: '#7b5b52', iris: ['#7a2f14', '#de7a34'] }, new THREE.Texture(), new THREE.Vector2(1, 1)); for (const line of [false, true]) { put(t.skin(line)); put(t.hair(line)); } put(t.brow()); }
  for (const k of ['out', 'far', 'in']) { put(archMaterial(k)); put(leafMaterial(k)); } for (const m of [shaftMaterial('in'), shaftMaterial('out'), lakeMaterial(), mirrorMaterial(), smokeMaterial(), ...fxMaterials()]) put(m); put(new THREE.LineBasicMaterial(), THREE.Line); return S;
}
let shelf = null;
// world が偽なら見本、真ならいま世界にある物と仕上げの絵づくり。約束は、できあがったら果たされる(待つあいだも画は止まらない)
export function warm(eng, world) {
  const r = eng.renderer, P = eng.pipe, L = [], go = (scene, cam, target) => { r.setRenderTarget(target); L.push(r.compileAsync(scene, cam)); }; if (!world) go(shelf ||= samples(), eng.camera, P.main); else { go(eng.scene, eng.camera, P.main); for (const [m, t] of [[P.mDown, P.bl[0]], [P.mUp, P.bl[0]], [P.mRay, P.rayT], [P.mDof, P.dofT], [P.mFin, null]]) { P.quad.material = m; go(P.qs, P.qc, t); } }
  r.setRenderTarget(null); return Promise.all(L);
}
