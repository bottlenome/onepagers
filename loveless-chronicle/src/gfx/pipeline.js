// 描画の流れ: 影 → 本体(HDR) → 光のにじみ・光の筋・ぼけ → 色づくり
import { shadowForms } from './lod.js';
import * as THREE from 'three';
import { U } from './env.js';

export const QUALITY = {
  low: { lod: .5, scale: .75, cap: 1, px: 48, msaa: 0, shadow: 1024, near: 16, far: 58, farEvery: 6, nearEvery: 2, grass: [[330, 5.5, 15, .030, .50, .012]], tree: [20, 60, 300], detail: .8, bloom: 4, rays: 0, soft: 0, fxaa: 1, parts: 500 },
  medium: { lod: 1, scale: 1, cap: 1.25, px: 80, msaa: 4, shadow: 1536, near: 17, far: 74, farEvery: 3, grass: [[620, 5.5, 22, .024, .52, .014], [300, 11, 46, .055, .56, .010]], tree: [30, 96, 460], detail: 1, bloom: 5, rays: 1, soft: 0, fxaa: 0, parts: 1000 },
  high: { lod: 1.7, scale: 1, cap: 1.75, px: 130, msaa: 4, shadow: 2048, near: 18, far: 92, farEvery: 2, grass: [[900, 5.5, 25, .021, .54, .015], [560, 11, 66, .046, .58, .012]], tree: [44, 135, 640], detail: 1.35, bloom: 6, rays: 1, soft: 1, fxaa: 0, parts: 1600 },
};
const VS = 'varying vec2 vUv; void main(){ vUv=position.xy*.5+.5; gl_Position=vec4(position.xy,0.,1.); }';
const mat = (fragmentShader, uniforms, extra = {}) => new THREE.ShaderMaterial({ vertexShader: VS, fragmentShader: 'precision highp float; varying vec2 vUv;\n' + fragmentShader, uniforms, depthTest: false, depthWrite: false, ...extra });
const u = v => ({ value: v });

export class Pipeline {
  constructor(renderer, q) {
    this.r = renderer; this.q = q; this.scale = q.scale; this.frame = 0; renderer.autoClear = false; renderer.info.autoReset = false; renderer.shadowMap.enabled = false; renderer.sortObjects = true;
    const tri = new THREE.BufferGeometry(); tri.setAttribute('position', new THREE.Float32BufferAttribute([-1, -1, 0, 3, -1, 0, -1, 3, 0], 3)); this.quad = new THREE.Mesh(tri); this.quad.frustumCulled = false; this.qs = new THREE.Scene(); this.qs.add(this.quad); this.qc = new THREE.Camera();
    // 影(近・遠の二段を横に並べる)
    this.mkShadow();
    const dd = new THREE.DepthTexture(1, 1, THREE.UnsignedIntType); dd.compareFunction = THREE.LessEqualCompare; this.dummy = new THREE.WebGLRenderTarget(1, 1, { depthTexture: dd }); renderer.setRenderTarget(this.dummy); renderer.clear(true, true, false); this.dummyTex = dd; U.uShadow.value = dd;
    this.sc = [q.near, q.far].map(r => { const c = new THREE.OrthographicCamera(-r, r, r, -r, 1, 420); c.layers.set(1); c.matrixAutoUpdate = false; return c; });
    this.p = { exposure: 1, sat: 1, tint: new THREE.Vector3(1, 1, 1), vig: .22, bloom: .16, fade: new THREE.Vector4(0, 0, 0, 0), grain: .05, dof: new THREE.Vector3(0, 6, 0), ink: 0, hurt: 0, slow: 0, rays: 0, paper: 0 };
    this.build(); this.resize();
  }
  mkShadow() {
    this.shadowTex?.dispose(); this.shadow?.dispose(); const S = this.q.shadow, sd = new THREE.DepthTexture(S * 2, S, THREE.UnsignedIntType); sd.compareFunction = THREE.LessEqualCompare; sd.minFilter = sd.magFilter = THREE.LinearFilter;
    this.shadow = new THREE.WebGLRenderTarget(S * 2, S, { depthTexture: sd, generateMipmaps: false, format: THREE.RedFormat, type: THREE.UnsignedByteType }); this.shadowTex = sd; this.fresh = true;
  }
  // 遊びながら画質を変える(q の中身が入れ替わったあとに呼ぶ)
  requality() { this.mkShadow(); this.scale = this.q.scale; this.main.width = 0; this.resize(this.w, this.h, this.dpr0); }
  build() {
    const T = { tex: u(null), px: u(new THREE.Vector2()) };
    this.mDown = mat(`uniform sampler2D tex; uniform vec2 px; uniform float first; vec3 s(vec2 o){ vec3 c=texture(tex,vUv+o*px).rgb; if(first>.5){ c=vec3(c.r>0.?c.r:0.,c.g>0.?c.g:0.,c.b>0.?c.b:0.); c=min(c,vec3(24.)); float l=max(c.r,max(c.g,c.b)); c*=smoothstep(.85,2.2,l); } return c; }
      void main(){ vec3 c=s(vec2(0.))*4.+s(vec2(-1.,-1.))+s(vec2(1.,-1.))+s(vec2(-1.,1.))+s(vec2(1.,1.))+(s(vec2(-2.,0.))+s(vec2(2.,0.))+s(vec2(0.,-2.))+s(vec2(0.,2.)))*1.; gl_FragColor=vec4(c/12.,1.); }`, { ...T, first: u(0) });
    this.mUp = mat(`uniform sampler2D tex; uniform vec2 px; void main(){ vec3 c=vec3(0.); c+=texture(tex,vUv+px*vec2(-1,-1)).rgb+texture(tex,vUv+px*vec2(1,-1)).rgb+texture(tex,vUv+px*vec2(-1,1)).rgb+texture(tex,vUv+px*vec2(1,1)).rgb; c+=2.*(texture(tex,vUv+px*vec2(0,-1)).rgb+texture(tex,vUv+px*vec2(0,1)).rgb+texture(tex,vUv+px*vec2(-1,0)).rgb+texture(tex,vUv+px*vec2(1,0)).rgb); c+=4.*texture(tex,vUv).rgb; gl_FragColor=vec4(c/16.,1.); }`, { tex: u(null), px: u(new THREE.Vector2()) }, { blending: THREE.AdditiveBlending, transparent: true });
    this.mRay = mat(`uniform sampler2D dep,tex; uniform vec3 sun; void main(){ vec2 d=(sun.xy-vUv)*.055; vec2 p=vUv; float a=0.,w=1.,s=0.; for(int i=0;i<16;i++){ p+=d; vec2 q=clamp(p,0.,1.); float z=texture(dep,q).r; float l=smoothstep(.55,1.6,dot(texture(tex,q).rgb,vec3(.33))); a+=step(.99999,z)*l*w; s+=w; w*=.94; } float r=length((sun.xy-vUv)*vec2(1.6,1.)); gl_FragColor=vec4(vec3(a/s*smoothstep(1.3,.1,r)*sun.z),1.); }`, { dep: u(null), tex: u(null), sun: u(new THREE.Vector3()) });
    this.mDof = mat(`uniform sampler2D tex,dep; uniform vec2 px; uniform vec3 foc; uniform vec2 nf; float lz(vec2 p){ float z=texture(dep,p).r*2.-1.; return 2.*nf.x*nf.y/(nf.y+nf.x-z*(nf.y-nf.x)); } float coc(float z){ return clamp((z-foc.y)/max(z,.1)*foc.x,-.55,1.)*foc.z; }
      void main(){ float z0=lz(vUv), c0=abs(coc(z0)); vec3 s=texture(tex,vUv).rgb; float w=1.; for(int i=0;i<28;i++){ float k=(float(i)+.5)/28.; float a=float(i)*2.39996; float r=sqrt(k)*13.; vec2 p=vUv+vec2(cos(a),sin(a))*r*px; float z=lz(p); float c=abs(coc(z)); c=z>z0?min(c,c0):c; float g=smoothstep(r-2.,r+1.,c*13.); s+=min(texture(tex,p).rgb,vec3(12.))*g; w+=g; } gl_FragColor=vec4(s/w,1.); }`, { tex: u(null), dep: u(null), px: u(new THREE.Vector2()), foc: u(new THREE.Vector3()), nf: u(new THREE.Vector2()) });
    this.mFin = mat(`uniform sampler2D tex,blm,ray,uNoise; uniform vec2 px; uniform vec4 fade; uniform vec3 tint,rayc; uniform float exposure,sat,vig,bloom,grain,time,hurt,slow,paper,fxaa;
      vec3 S(vec2 p){ return texture(tex,p).rgb; }
      float L(vec3 c){ c=c/(1.+c); return dot(c,vec3(.3,.6,.1)); }
      vec3 aa(vec2 p){ vec3 m=S(p); if(fxaa<.5) return m; float a=L(S(p+px*vec2(-1,-1))),b=L(S(p+px*vec2(1,-1))),c=L(S(p+px*vec2(-1,1))),d=L(S(p+px*vec2(1,1))),e=L(m); float lo=min(e,min(min(a,b),min(c,d))),hi=max(e,max(max(a,b),max(c,d))); if(hi-lo<.03) return m; vec2 q=vec2(-((a+b)-(c+d)),(a+c)-(b+d)); float r=max((a+b+c+d)*.03,.008); q=clamp(q/(min(abs(q.x),abs(q.y))+r),-6.,6.)*px; vec3 A=.5*(S(p+q*(1./3.-.5))+S(p+q*(2./3.-.5))); vec3 B=A*.5+.25*(S(p-q*.5)+S(p+q*.5)); float lb=L(B); return lb<lo||lb>hi?A:B; }
      // 中間調を保ち、明るい所だけをなめらかに寝かせる曲線
      vec3 tone(vec3 x){ const float P=1.,a=1.0,m=.24,l=.40,c=1.14; float l0=((P-m)*l)/a; float S0=m+l0,S1=m+a*l0; float C2=(a*P)/(P-S1); vec3 w0=1.-smoothstep(vec3(0.),vec3(m),x),w2=step(vec3(m+l0),x),w1=1.-w0-w2; vec3 T=m*pow(x/m,vec3(c)); vec3 Lz=m+a*(x-m); vec3 Sh=P-(P-S1)*exp(-C2*(x-S0)/P); return T*w0+Lz*w1+Sh*w2; }
      vec3 srgb(vec3 c){ return mix(c*12.92,1.055*pow(max(c,vec3(1e-5)),vec3(1./2.4))-.055,step(.0031308,c)); }
      void main(){ vec2 uv=vUv; vec2 q=uv-.5; if(slow>0.) uv+=q*dot(q,q)*-.05*slow; vec3 c=aa(uv); if(slow>0.){ c.r=mix(c.r,S(uv+q*.006*slow).r,.8); c.b=mix(c.b,S(uv-q*.006*slow).b,.8); }
        vec3 b=texture(blm,uv).rgb; c=mix(c,b,bloom*.35)+b*bloom*.55; c+=rayc*texture(ray,uv).r; c*=exposure*tint;
        float v=dot(q*vec2(1.,.85),q*vec2(1.,.85)); c*=1.-vig*smoothstep(.10,.62,v)*1.35; c=tone(c);
        float l=dot(c,vec3(.2126,.7152,.0722)); c=max(mix(vec3(l),c,sat),0.); c=mix(c,c*c*(3.-2.*c),.16); c+=vec3(.014,.008,.030)*(1.-smoothstep(0.,.35,l)); c*=mix(vec3(1.),vec3(1.025,1.0,.965),smoothstep(.35,1.,l));
        c=srgb(clamp(c,0.,1.)); float g=texture(uNoise,uv/px*.0021).a+texture(uNoise,uv/px*.0009+.3).g*.6-.8; c+=g*grain*(.55-.35*l); 
        if(hurt>0.){ float e=smoothstep(.12,.55,v+(texture(uNoise,uv*1.3+time*.02).r-.5)*.25); c=mix(c,vec3(.10,.03,.06),e*hurt); }
        if(paper>0.){ float n=texture(uNoise,uv*vec2(1.7,1.)).g; vec3 pc=vec3(.955,.925,.862)*(.965+.05*n); float k=smoothstep(1.-paper-.22,1.-paper+.02,texture(uNoise,uv*.85+.2).r*.9+.05); c=mix(c,pc,paper>=1.?1.:k); }
        c=mix(c,fade.rgb,fade.a); gl_FragColor=vec4(c,1.); }`, { tex: u(null), blm: u(null), ray: u(null), uNoise: U.uNoise, px: u(new THREE.Vector2()), fade: u(this.p.fade), tint: u(this.p.tint), rayc: u(new THREE.Vector3()), exposure: u(1), sat: u(1), vig: u(.2), bloom: u(.1), grain: u(.05), time: u(0), hurt: u(0), slow: u(0), paper: u(0), fxaa: u(this.q.fxaa) });
  }
  // 小さい画面(スマートフォン)では、q.px 万画素までは細かく描く。縮めた幅のままだと、人の顔が数十画素しかなく、つぶれて見える。画面の持つ細かさは超えない
  resize(w = innerWidth, h = innerHeight, dpr = devicePixelRatio) {
    const q = this.q, k = Math.max(Math.min(dpr, q.cap) * q.scale, Math.min(dpr, Math.sqrt(q.px * 1e4 / Math.max(1, w * h)))); this.w = w; this.h = h; this.dpr0 = dpr; this.dpr = k / q.scale; this.r.setPixelRatio(Math.min(dpr, this.dpr)); this.r.setSize(w, h, false); this.alloc();
  }
  setScale(s) { s = Math.round(s * 20) / 20; if (s === this.scale) return; this.scale = s; this.alloc(); }
  alloc() {
    const W = Math.max(64, Math.round(this.w * this.dpr * this.scale)), H = Math.max(64, Math.round(this.h * this.dpr * this.scale)); if (this.main && this.main.width === W && this.main.height === H) return;
    this.main?.dispose(); this.main?.depthTexture?.dispose(); this.bl?.forEach(t => t.dispose()); this.dofT?.dispose(); this.rayT?.dispose();
    const o = { type: THREE.HalfFloatType, format: THREE.RGBAFormat, minFilter: THREE.LinearFilter, magFilter: THREE.LinearFilter, generateMipmaps: false, depthBuffer: false };
    const d = new THREE.DepthTexture(W, H, THREE.UnsignedIntType); d.minFilter = d.magFilter = THREE.NearestFilter; this.main = new THREE.WebGLRenderTarget(W, H, { ...o, depthBuffer: true, depthTexture: d, samples: this.q.msaa });
    this.bl = []; let w = W, h = H; for (let i = 0; i < this.q.bloom; i++) { w = Math.max(2, w >> 1); h = Math.max(2, h >> 1); this.bl.push(new THREE.WebGLRenderTarget(w, h, o)); }
    this.dofT = new THREE.WebGLRenderTarget(W, H, o); this.rayT = new THREE.WebGLRenderTarget(Math.max(2, W >> 2), Math.max(2, H >> 2), { ...o, type: THREE.UnsignedByteType }); this.fresh = true;
  }
  pass(m, target) { this.quad.material = m; this.r.setRenderTarget(target); this.r.render(this.qs, this.qc); }
  shadows(scene, focus) {
    const S = this.q.shadow, R = [this.nearR || this.q.near, this.q.far], dir = U.uSunDir.value, r = this.r; U.uShadow.value = this.dummyTex; U.uPass.value = 1; if (this.frame === 0 || this.fresh) this.force = 2;
    const up = Math.abs(dir.y) > .97 ? new THREE.Vector3(0, 0, 1) : new THREE.Vector3(0, 1, 0), M = new THREE.Matrix4().lookAt(dir, new THREE.Vector3(), up), inv = M.clone().transpose();
    shadowForms(true); for (let c = 0; c < 2; c++) {
      if (!this.force && (c ? this.frame % this.q.farEvery : (this.frame + 1) % (this.q.nearEvery || 1))) continue;
      const p = focus.clone().applyMatrix4(inv), tx = 2 * R[c] / S; p.x = Math.round(p.x / tx) * tx; p.y = Math.round(p.y / tx) * tx; p.applyMatrix4(M); const cam = this.sc[c];
      cam.matrixWorld.copy(M).setPosition(p.x + dir.x * 200, p.y + dir.y * 200, p.z + dir.z * 200); cam.matrixWorldInverse.copy(cam.matrixWorld).invert(); cam.matrixWorldAutoUpdate = false; cam.left = cam.bottom = -R[c]; cam.right = cam.top = R[c]; cam.updateProjectionMatrix();
      r.setRenderTarget(this.shadow); this.shadow.viewport.set(c * S, 0, S, S); this.shadow.scissor.set(c * S, 0, S, S); this.shadow.scissorTest = true; r.setRenderTarget(this.shadow); r.clear(true, true, false); r.render(scene, cam);
      const b = new THREE.Matrix4().set(.25, 0, 0, .25 + c * .5, 0, .5, 0, .5, 0, 0, .5, .5, 0, 0, 0, 1); U.uShadowM.value[c].copy(b).multiply(cam.projectionMatrix).multiply(cam.matrixWorldInverse);
    }
    shadowForms(false); if (this.force) this.force--; U.uShadowC.value.copy(focus); U.uShadowP.value.set(1 / S, U.uShadowP.value.y, R[0], R[1]); U.uShadow.value = this.shadowTex; U.uPass.value = 0;
  }
  render(scene, cam, focus, dt = .016) {
    const r = this.r, p = this.p; r.info.reset(); scene.updateMatrixWorld(); if (U.uShadowP.value.y > 0) this.shadows(scene, focus);
    U.uLinePx.value = (this.q.msaa ? .6 : 1.15) * 2 * Math.tan((cam.fov || 50) * Math.PI / 360) / this.main.height; U.uLineHard.value = this.q.msaa ? 0 : 1;
    r.setRenderTarget(this.main); r.clear(true, true, false); r.render(scene, cam); let src = this.main; this.fresh = false; this.frame++;
    if (p.dof.x > .01) { const m = this.mDof.uniforms; m.tex.value = src.texture; m.dep.value = this.main.depthTexture; m.px.value.set(1 / src.height * (src.height / src.width), 1 / src.height).multiplyScalar(src.height / 620); m.foc.value.set(p.dof.x, p.dof.y, 1); m.nf.value.set(cam.near, cam.far); this.pass(this.mDof, this.dofT); src = this.dofT; }
    const n = this.bl.length; for (let i = 0; i < n; i++) { const s = i ? this.bl[i - 1] : src, m = this.mDown.uniforms; m.tex.value = s.texture; m.px.value.set(1 / s.width, 1 / s.height); m.first.value = i ? 0 : 1; this.pass(this.mDown, this.bl[i]); }
    for (let i = n - 1; i > 0; i--) { const m = this.mUp.uniforms; m.tex.value = this.bl[i].texture; m.px.value.set(1 / this.bl[i].width, 1 / this.bl[i].height); this.pass(this.mUp, this.bl[i - 1]); }
    let ray = 0; if (this.q.rays && p.rays > 0) { const s = U.uSunDir.value.clone().multiplyScalar(1000).add(cam.position).project(cam), f = new THREE.Vector3(0, 0, -1).applyQuaternion(cam.quaternion).dot(U.uSunDir.value); if (f > .1 && s.z < 1.5) { ray = Math.min(1, (f - .1) * 3) * p.rays; const m = this.mRay.uniforms; m.dep.value = this.main.depthTexture; m.tex.value = this.main.texture; m.sun.value.set(s.x * .5 + .5, s.y * .5 + .5, 1); this.pass(this.mRay, this.rayT); } }
    const m = this.mFin.uniforms; m.tex.value = src.texture; m.blm.value = this.bl[0].texture; m.ray.value = this.rayT.texture; m.rayc.value.copy(U.uSunCol.value).multiplyScalar(.10 * ray); m.px.value.set(1 / src.width, 1 / src.height); m.time.value += dt;
    for (const k of ['exposure', 'vig', 'bloom', 'grain', 'hurt', 'slow', 'paper']) m[k].value = p[k]; m.sat.value = p.sat; this.pass(this.mFin, null);
  }
}
