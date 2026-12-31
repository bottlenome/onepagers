// 地形: 高さの読み込み・問い合わせと、連続LODの描画
import * as THREE from 'three';
import { U, uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, GROUND, defs } from './glsl.js';
import { clamp, fetchGz } from '../core/util.js';
const S = 1536, R = 1024, ST = S / R;

export class Terrain {
  // shape: 読みこんだ高さと地面の種類を、使う前に手直しする(始まりの5分の山道だけが使う)
  static async load(url, shape) {
    const buf = await fetchGz(url), dv = new DataView(buf), hl = dv.getUint32(0, true), head = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, hl)));
    const b = new Uint8Array(buf, 4 + hl), n = R * R, H = new Float32Array(n), k = (head.hi - head.lo) / 65535;
    for (let j = 0; j < R; j++) { let a = 0; for (let i = 0; i < R; i++) { const q = j * R + i; a = (a + (b[q] | b[n + q] << 8)) & 65535; H[q] = head.lo + a * k; } }
    const plane = (off, res) => { const o = new Uint8Array(res * res); for (let j = 0; j < res; j++) { let a = 0; for (let i = 0; i < res; i++) { a = (a + b[off + j * res + i]) & 255; o[j * res + i] = a; } } return o; };
    const A = [0, 1, 2, 3].map(i => plane(n * (2 + i), R)), rb = head.resB, B = [0, 1, 2, 3].map(i => plane(n * 6 + i * rb * rb, rb));
    shape?.(H, A, B, rb); return new Terrain(H, A, B, rb, head.river);
  }
  constructor(H, A, B, rb, river) {
    Object.assign(this, { H, A, B, rb, river });
    const rgba = (P, res) => { const d = new Uint8Array(res * res * 4); for (let i = 0; i < res * res; i++) for (let c = 0; c < 4; c++) d[i * 4 + c] = P[c][i]; const t = new THREE.DataTexture(d, res, res); t.minFilter = THREE.LinearMipmapLinearFilter; t.magFilter = THREE.LinearFilter; t.generateMipmaps = true; t.needsUpdate = true; return t; };
    U.uCtrlA.value = rgba(A, R); U.uCtrlB.value = rgba(B, rb);
    const ht = new THREE.DataTexture(H, R, R, THREE.RedFormat, THREE.FloatType); ht.needsUpdate = true; U.uHeight.value = ht;
    const nd = new Uint8Array(R * R * 4);
    for (let j = 0; j < R; j++) for (let i = 0; i < R; i++) {
      const q = j * R + i, x = (H[j * R + Math.max(0, i - 1)] - H[j * R + Math.min(R - 1, i + 1)]) / (2 * ST), z = (H[Math.max(0, j - 1) * R + i] - H[Math.min(R - 1, j + 1) * R + i]) / (2 * ST), l = 1 / Math.hypot(x, 1, z);
      nd[q * 4] = (x * l * .5 + .5) * 255; nd[q * 4 + 1] = (z * l * .5 + .5) * 255; nd[q * 4 + 3] = 255;
    }
    const nt = new THREE.DataTexture(nd, R, R); nt.minFilter = THREE.LinearMipmapLinearFilter; nt.magFilter = THREE.LinearFilter; nt.generateMipmaps = true; nt.needsUpdate = true; U.uTNormal.value = nt;
    this.initMesh();
  }
  // --- 問い合わせ ---
  height(x, z) {
    const u = clamp((x + S / 2) / ST - .5, 0, R - 1.001), v = clamp((z + S / 2) / ST - .5, 0, R - 1.001), i = u | 0, j = v | 0, fx = u - i, fz = v - j, q = j * R + i, H = this.H;
    const a = H[q], b = H[q + 1], c = H[q + R], d = H[q + R + 1];
    return fx + fz < 1 ? a + fx * (b - a) + fz * (c - a) : d + (1 - fx) * (c - d) + (1 - fz) * (b - d);
  }
  normal(x, z, out) { const e = 1, h = this.height(x, z); return out.set(this.height(x - e, z) - this.height(x + e, z), 2 * e, this.height(x, z - e) - this.height(x, z + e)).normalize(); }
  slope(x, z) { const e = 1; return Math.hypot(this.height(x + e, z) - this.height(x - e, z), this.height(x, z + e) - this.height(x, z - e)) / (2 * e); }
  ctrl(c, x, z) { const i = clamp((x + S / 2) / ST | 0, 0, R - 1), j = clamp((z + S / 2) / ST | 0, 0, R - 1); return this.A[c][j * R + i] / 255; }
  biome(x, z) { const k = this.rb / S, i = clamp((x + S / 2) * k | 0, 0, this.rb - 1), j = clamp((z + S / 2) * k | 0, 0, this.rb - 1), q = j * this.rb + i, [f, w, d, m] = this.B.map(p => p[q] / 255); return { forest: f, waste: w, demon: d, mount: m, grass: Math.max(0, 1 - f - w - d - m) }; }
  // --- 描画 ---
  initMesh() {
    const N = 32, pos = [], idx = [];
    for (let j = 0; j <= N; j++) for (let i = 0; i <= N; i++) pos.push(i, 0, j);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) { const a = j * (N + 1) + i, b = a + 1, c = a + N + 1, d = c + 1; idx.push(a, c, b, b, c, d); }
    const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setIndex(idx);
    this.node = new THREE.InstancedBufferAttribute(new Float32Array(400 * 4), 4); this.node.setUsage(THREE.DynamicDrawUsage); g.setAttribute('aNode', this.node); g.instanceCount = 0;
    // 48mごとの最低・最高(カリング用)
    this.mm = []; let res = 32; { const lo = new Float32Array(res * res).fill(1e9), hi = new Float32Array(res * res).fill(-1e9); for (let j = 0; j < R; j++) for (let i = 0; i < R; i++) { const q = (j >> 5) * res + (i >> 5), h = this.H[j * R + i]; if (h < lo[q]) lo[q] = h; if (h > hi[q]) hi[q] = h; } this.mm.push([res, lo, hi]); }
    while (res > 1) { const [r0, l0, h0] = this.mm.at(-1); res >>= 1; const lo = new Float32Array(res * res), hi = new Float32Array(res * res); for (let j = 0; j < res; j++) for (let i = 0; i < res; i++) { const q = [0, 1, r0, r0 + 1].map(k => (j * 2) * r0 + i * 2 + k); lo[j * res + i] = Math.min(...q.map(k => l0[k])); hi[j * res + i] = Math.max(...q.map(k => h0[k])); } this.mm.push([res, lo, hi]); }
    this.material = new THREE.ShaderMaterial({ defines: defs(),
      uniforms: uniforms(),
      // 頂点の位置は「場所と距離」だけで決まるので、段の違う面のあいだに隙間ができない
      vertexShader: `${COMMON_V}${GROUND} attribute vec4 aNode; varying vec3 vW;
        void main(){ vec2 org=vec2(-TS*.5+.75); float sc=aNode.z, r=aNode.w; vec2 xz=aNode.xy+position.xz*sc;
          for(int i=0;i<3;i++){ float d=length(vec3(xz.x,heightAt(xz),xz.y)-uCam); float k=clamp((d-r*.70)/(r*.24),0.,1.);
            vec2 id=floor((xz-org)/sc+.5); vec2 o=mod(id,2.); xz-=o*sc*k; if(k<1.) break; sc*=2.; r*=2.; }
          vW=vec3(xz.x,heightAt(xz),xz.y); gl_Position=projectionMatrix*viewMatrix*vec4(vW,1.); }`,
      fragmentShader: `${COMMON}${SURF}${GROUND} varying vec3 vW;
        void main(){ if(uPass>.5) return; vec3 n=terrainN(vW.xz); Gnd g=ground(vW.xz,vW.y,n); vec3 v=normalize(uCam-vW); float d=length(uCam-vW);
          float near=1.-smoothstep(28.,85.,d); vec4 s=surfTri(vW,n,g.layer,g.rock>.5?.16:.42); vec4 s2=surfTri(vW,n,g.layer,g.rock>.5?.045:.09);
          vec3 c=g.col*mix(1.,s.b*2.05,near*.85)*mix(1.,s2.b*2.05,.55);
          vec3 bn=mix(surfBump(vW,n,g.layer,g.rock>.5?.045:.09,g.rock>.5?1.1:.45),surfBump(vW,n,g.layer,g.rock>.5?.16:.42,g.rock>.5?.9:.7),near*.6);
          float ao=texture(uCtrlA,mapUV(vW.xz)).b; ao=mix(.55,1.,ao);
          float sh=shadowAt(vW,n)*cloudShade(vW); float nl=sat(dot(bn,uSunDir)); float w=mix(nl,sat((dot(bn,uSunDir)+.25)/1.25),g.grass);
          vec3 amb=mix(uAmbGnd,uAmbSky,bn.y*.4+.6)*ao+uSunCol*.055*ao;
          vec3 col=c*(uSunCol*w*sh+amb+pointLights(vW,bn,.3));
          float gl=mix(.05,.55,uWet)*(1.-g.grass*.6)+g.road*.03; vec3 hv=normalize(v+uSunDir); col+=uSunCol*sh*pow(sat(dot(bn,hv)),60.)*gl*.6; col=mix(col,col*.72+skyBase(reflect(-v,bn))*.10,uWet*(1.-g.grass*.7));
          gl_FragColor=vec4(finish(col,vW,bn,v),1.); }`,
    });
    this.mesh = new THREE.Mesh(g, this.material); this.mesh.frustumCulled = false; this.mesh.renderOrder = 5; this.mesh.matrixAutoUpdate = false;
  }
  update(cam, frustum, detail = 1) {
    const RNG = [0, 1, 2, 3, 4, 5].map(l => 104 * detail * 2 ** l), arr = this.node.array, box = new THREE.Box3(), c = cam.position; let n = 0;
    const visit = (lv, i, j) => {
      const [res, lo, hi] = this.mm[lv], sz = 48 * 2 ** lv, x = -S / 2 + ST / 2 + i * sz, z = -S / 2 + ST / 2 + j * sz, q = j * res + i;
      box.min.set(x, lo[q] - 2, z); box.max.set(x + sz, hi[q] + 2, z + sz); if (frustum && !frustum.intersectsBox(box)) return;
      const d = box.distanceToPoint(c);
      if (lv > 0 && d < RNG[lv - 1]) { for (let b = 0; b < 2; b++) for (let a = 0; a < 2; a++) visit(lv - 1, i * 2 + a, j * 2 + b); return; }
      if (n < 400) { arr[n * 4] = x; arr[n * 4 + 1] = z; arr[n * 4 + 2] = sz / 32; arr[n * 4 + 3] = lv < 5 ? RNG[lv] : 1e9; n++; }
    };
    const top = 4, tr = this.mm[top][0]; for (let j = 0; j < tr; j++) for (let i = 0; i < tr; i++) visit(top, i, j);
    this.mesh.geometry.instanceCount = n; this.node.needsUpdate = true; this.node.clearUpdateRanges?.(); this.node.addUpdateRange?.(0, n * 4);
  }
}
