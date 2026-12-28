// 建物の材質: 絵の具で塗ったような陰影、稜の擦れ、夜の窓、はためく布、水面、葉の貼り絵、光の筋
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, defs } from './glsl.js';
import { rng, lerp, TAU } from '../core/util.js';

const V3 = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z);
export const ARCH = {
  uNight: { value: 0 },                 // 0=昼 1=夜。Sites.update が空の明るさから決める
  uGlow: { value: V3(1.0, .60, .27) },  // 焼き込んだ夜の灯りの色
  uDyn: { value: .35 },                 // 内部で、動く点光源を形に足す割合(灯りは焼き込み済みのため)
  uLeafA: { value: null },
  uAirUp: { value: V3(.10, .11, .16) }, uAirDn: { value: V3(.05, .05, .07) },
};
const own = () => ({ uNight: ARCH.uNight, uGlow: ARCH.uGlow, uDyn: ARCH.uDyn, uAirUp: ARCH.uAirUp, uAirDn: ARCH.uAirDn });
const HEAD = COMMON_V.replace('#define PI 3.14159265', '');

const VERT = /* glsl */`
attribute vec4 aNrm,aCol,aMat; attribute vec2 aUV; varying vec3 vW,vN; varying vec4 vC; varying vec2 vUv; varying float vG; flat varying vec4 vM;
#ifdef INTERIOR
attribute vec4 aLit; varying vec3 vL;
#endif
void main(){
  vec3 n=normalize(mat3(modelMatrix)*aNrm.xyz); vec4 wp=modelMatrix*vec4(position,1.); int slot=int(aMat.w*255.+.5);
  if(slot==11){ float a=aMat.y; float ph=dot(wp.xz,vec2(1.7,1.3))+wp.y*1.9; float g=.45+.9*texture(uNoise,wp.xz*.011-uWind.xy*uTime*.05).r; float w=uWind.z*g; vec3 h=vec3(uWind.x,0.,uWind.y);
    wp.xyz+=a*w*(n*(sin(uTime*3.4-ph*1.6)*.16+sin(uTime*5.3-ph*2.7)*.06)+h*(.10+.05*sin(uTime*1.7+ph)))+vec3(0.,-a*a*.05*w,0.); }
  vW=wp.xyz; vN=n; vC=aCol; vM=aMat; vUv=aUV/1024.; vG=max(aNrm.w,0.);
  #ifdef INTERIOR
  vL=aLit.rgb*aLit.rgb*4.;
  #endif
  gl_Position=projectionMatrix*viewMatrix*wp;
}`;

const FRAG = /* glsl */`
varying vec3 vW,vN; varying vec4 vC; varying vec2 vUv; varying float vG; flat varying vec4 vM; uniform float uNight,uDyn; uniform vec3 uGlow,uAirUp,uAirDn;
#ifdef INTERIOR
varying vec3 vL;
#endif
// 遠くの目印は霧をうすくして、どこからでも形が読めるように
vec3 finishFar(vec3 col, vec3 wp, vec3 n, vec3 v){ float b=blankAmt(wp); if(b>.002) col=mix(col,toPaper(col,wp,n,v),smoothstep(.18,.8,b)); return applyFog(col,mix(uCam,wp,.52)); }
float flick(vec3 p){ float t=uTime*1.7+dot(floor(p*.5),vec3(3.1,1.7,5.3)); return .84+.10*sin(t*5.1)+.07*sin(t*8.7+1.3)+.05*sin(t*13.1); }
#ifdef MIRROR
uniform vec4 uMir;
#endif
void main(){
  if(uPass>.5) return;
  #ifdef MIRROR
    if(vW.y>uMir.w) discard;
  #endif
  int layer=int(vM.x*255.+.5), slot=int(vM.w*255.+.5); float em=vM.y, gloss=vM.z; vec3 n=normalize(vN), v=uCam-vW; float dist=length(v); v/=dist; float ao=vC.a; vec3 base=lin(vC.rgb);
  vec3 dpx=dFdx(vW),dpy=dFdy(vW),dnx=dFdx(n),dny=dFdy(n); vec2 ux=dFdx(vUv),uy=dFdy(vUv); float near=smoothstep(70.,14.,dist);
  vec4 s=texture(uSurf,vec3(vUv,float(layer))); vec3 bn=n; vec4 w1=texture(uNoise,vW.xz*.043+vW.y*.061), w2=texture(uNoise,vW.xz*.31+vW.y*vec2(.23,.29));
  if(slot==13){   // 水面
    vec2 a=texture(uNoise,vW.xz*.09+uTime*vec2(.012,.009)).rg-.5, b=texture(uNoise,vW.xz*.27-uTime*vec2(.017,-.013)).rg-.5; float mr=smoothstep(.6,.95,gloss),wr=mix(.42,.03,mr); bn=normalize(vec3((a.x+b.x*.8)*wr,1.,(a.y+b.y*.8)*wr)); float fr=mix(.03,.12,mr)+.9*pow(1.-sat(dot(bn,v)),5.); vec3 r=reflect(-v,bn); r.y=abs(r.y);
    #ifdef INTERIOR
      vec3 rc=vL*.9+uAirUp*1.5; vec3 c=base*(vL*.8+uAirUp)+rc*fr*.6;
    #else
      float sh=shadowAt(vW,n); vec3 rc=skyBase(normalize(r+vec3(0.,.05,0.))); rc=mix(rc,rc*rc*vec3(.42,.38,.62),mr); vec3 c=mix(base*(uAmbSky*.9+uSunCol*(.12+.2*sh)),rc,min(fr,.8))+uSunCol*sh*pow(sat(dot(bn,normalize(v+uSunDir))),320.)*1.6;
    #endif
    c+=pointLights(vW,bn,.6)*base*.8+base*em*2.2; float ri=smoothstep(.60,.68,texture(uNoise,vW.xz*.6+uTime*.03).g+a.x*.3); c+=ri*(1.-mr)*.05*(uAmbSky+.1); gl_FragColor=vec4(finish(c,vW,bn,v),1.); return; }
  if(dot(ux,ux)+dot(uy,uy)<1e-13) s=vec4(.5,.5,.4717,s.a);   // 遠景の形には模様の座標がない
  if(layer>0){
    float k=layer==1?.5:layer==14?.7:layer==5?.75:1.; base*=mix(1.,s.b*2.12,k*mix(.45,1.,near)); vec2 t=(s.rg*2.-1.); vec3 q1=cross(dpy,n),q0=cross(n,dpx),T=q1*ux.x+q0*uy.x,B=q1*ux.y+q0*uy.y; float det=max(dot(T,T),dot(B,B));
    if(det>1e-20) bn=normalize(n+(T*t.x+B*t.y)*inversesqrt(det)*(layer==3?.12:layer==1||layer==14?.22:layer==7?.55:.75)*near);
  }
  // 手塗りのむら: 大きな色の揺れと、筆あと
  base*=1.+(w1.r-.5)*.30*vec3(1.,.92,.80)+(w2.g-.5)*.12; base=mix(base,base*vec3(1.06,.99,.90),smoothstep(.45,.7,w1.g)*.5);
  // 稜の擦れ: 法線の曲がりぐあいから、角だけ明るく
  float cur=(dot(dnx,dpx)+dot(dny,dpy))/(dot(dpx,dpx)+dot(dpy,dpy)+1e-9); float ed=smoothstep(7.,30.,cur)*smoothstep(26.,6.,dist); if(slot<9) base=mix(base,base*1.38+.012,ed*(.45+.55*smoothstep(.35,.65,w2.r)));
  float wet=uWet*smoothstep(-.2,.7,n.y); base*=mix(1.,.62,wet*(layer==3?.2:1.));
  vec3 aoc=mix(vec3(.30,.25,.37),vec3(1.),ao)*mix(.62,1.,ao);
  #ifdef INTERIOR
    float sh=mix(.42,1.,shadowAt(vW,n)); vec3 amb=mix(uAirDn,uAirUp,bn.y*.5+.5)*aoc; float bk=clamp(1.+dot(bn-n,normalize(v+vec3(0.,1.,0.)))*.9,.4,1.6); vec3 L=vL*bk*mix(1.,sh,smoothstep(.2,.8,n.y))+amb; vec3 pl=pointLights(vW,bn,.35)*mix(.45,1.,ao); L+=pl*uDyn; float sun=0.; vec3 sunC=vec3(0.);
  #else
    float sh=shadowAt(vW,n)*cloudShade(vW); float ndl=dot(bn,uSunDir); float st=smoothstep(-.02,.30,ndl)*.60+smoothstep(.26,.92,ndl)*.40; float lit=mix(sat(ndl),st,.55)*sh*mix(.55,1.,smoothstep(.10,.65,ao));
    vec3 amb=mix(uAmbGnd,uAmbSky,bn.y*.42+.58)*aoc*1.04+uSunCol*vec3(.135,.110,.080)*(1.-.62*n.y)*mix(ao,1.,.25); vec3 L=uSunCol*lit+amb+pointLights(vW,bn,.35)*mix(.5,1.,ao); L+=uGlow*vG*(.22+uNight*1.9)*(.93+.07*sin(uTime*2.+vW.x*.3+vW.z*.4)); vec3 sunC=uSunCol*sh;
  #endif
  vec3 c=base*L; vec3 hv=normalize(v+uSunDir); float nh=sat(dot(bn,hv)),nv=sat(dot(bn,v));
  if(layer==3){ vec3 r=reflect(-v,bn);
    #ifdef INTERIOR
      vec3 e=(vL*1.1+uAirUp)*(smoothstep(.2,.9,r.y*.5+.5)*1.1+.2);
    #else
      vec3 e=skyBase(normalize(vec3(r.x,abs(r.y)*.8+.05,r.z)))*mix(.25,1.05,smoothstep(.38,.62,r.y*.5+.5)); c+=sunC*(smoothstep(.95,.99,nh)*.35+pow(nh,24.)*.12)*gloss*mix(vec3(1.),base,.4);
    #endif
    c=mix(c,base*e*1.5,.5*gloss*mix(.4,1.,ao)); }
  #ifndef INTERIOR
  else { float g=mix(gloss,.75,wet); c+=sunC*pow(nh,mix(8.,80.,g))*g*g*.5; c=mix(c,c*.8+skyBase(reflect(-v,bn))*.12,wet); }
  #endif
  if(slot==9){    // 窓: 昼は空を映す硝子、夜は暖かい灯り
    #ifdef INTERIOR
      float nt=1.; vec3 sk=vec3(.1);
    #else
      float nt=uNight; vec3 r=reflect(-v,bn); vec3 sk=skyBase(normalize(vec3(r.x,abs(r.y)+.05,r.z)));
    #endif
    float fr=.10+.75*pow(1.-nv,3.); vec3 day=mix(vec3(.035,.050,.066)*(lum(uAmbSky)*2.2+.2),sk*.75,fr)+sunC_SPEC; vec2 q=vUv-.5; float gl=1.15-.9*dot(q,q)*1.6; float gs=smoothstep(.11,.03,abs(vUv.x*.55+vUv.y*.83-.72))+.6*smoothstep(.045,.0,abs(vUv.x*.55+vUv.y*.83-.94)); day+=sk*gs*.20*(1.-nt); vec3 warm=base*(1.9*em*gl)*(.9+.1*flick(vW)); c=mix(day,warm+day*.25,nt*em); }
  else if(slot==10){ float f=flick(vW); c=base*mix(vec3(1.),vec3(1.15,.95,.8),1.-f)*(2.6*f+.4)*max(em,.25); }
  else if(slot==12){ c+=base*em*(2.6+.35*sin(uTime*1.3+dot(vW,vec3(.31,.17,.23)))); }
  else if(em>0.&&slot!=11) c+=base*em*2.;
  if(slot==15) c=toPaper(c,vW,bn,v)*mix(.55,1.,ao);
  #ifdef MIRROR
    c*=uMir.rgb;
  #endif
  #ifndef MIRROR
    cutaway(vW,n);
  #endif
  #ifdef FAR
    gl_FragColor=vec4(finishFar(c,vW,bn,v),1.);
  #else
    gl_FragColor=vec4(finish(c,vW,bn,v),1.);
  #endif
}`.replace('sunC_SPEC', 'SPEC');

const cache = new Map();
// kind: 'out' 屋外 / 'far' 遠くの目印 / 'in' 内部
export function archMaterial(kind = 'out') {
  if (cache.has(kind)) return cache.get(kind); const d = kind === 'in' ? { INTERIOR: 1, SPEC: 'vec3(0.)' } : { ...(kind === 'far' ? { FAR: 1 } : {}), SPEC: 'sunC*pow(nh,260.)*1.4' };
  const m = new THREE.ShaderMaterial({ defines: defs(d), uniforms: uniforms(own()), vertexShader: HEAD + VERT, fragmentShader: COMMON + SURF + FRAG }); cache.set(kind, m); return m;
}

// 湖に映る逆さの世界。水面より上へはみ出した所は捨てる
export function mirrorMaterial(y = 0, tint = '#8090b8') {
  const k = 'mir'; let m = cache.get(k); if (!m) { m = new THREE.ShaderMaterial({ defines: defs({ INTERIOR: 1, MIRROR: 1, SPEC: 'vec3(0.)' }), uniforms: uniforms({ ...own(), uMir: { value: new THREE.Vector4() } }), vertexShader: HEAD + VERT, fragmentShader: COMMON + SURF + FRAG }); cache.set(k, m); }
  const c = new THREE.Color(tint); m.uniforms.uMir.value.set(c.r, c.g, c.b, y); return m;
}

// ---------- 葉や花の貼り絵(アトラス 4×3) ----------  R:濃淡 G:花びらの部分 B:銀の縁
function leafAtlas() {
  const C = 256, cv = document.createElement('canvas'); cv.width = C * 4; cv.height = C * 3; const g = cv.getContext('2d', { willReadFrequently: true });
  const cell = (n, f) => { g.save(); g.translate((n % 4) * C, (n >> 2) * C); g.beginPath(); g.rect(3, 3, C - 6, C - 6); g.clip(); f(rng(90 + n)); g.restore(); };
  const leaf = (x, y, a, l, w, s) => { g.save(); g.translate(x, y); g.rotate(a); g.fillStyle = `rgb(${s},0,0)`; g.beginPath(); g.moveTo(0, 0); g.quadraticCurveTo(w, -l * .45, 0, -l); g.quadraticCurveTo(-w, -l * .45, 0, 0); g.fill(); g.strokeStyle = `rgb(${Math.max(0, s - 46)},0,0)`; g.lineWidth = 1.2; g.beginPath(); g.moveTo(0, 0); g.lineTo(0, -l * .85); g.stroke(); g.restore(); };
  cell(0, r => { for (let i = 0; i < 150; i++) { const t = i / 150, d = (1 - t * .85) * 92 * Math.sqrt(r() * .55 + .45 * (1 - t)), a = r() * TAU; leaf(C / 2 + Math.cos(a) * d, C / 2 + Math.sin(a) * d, a + Math.PI / 2 + (r() - .5) * 1.4, 40 * (.7 + r() * .6), 15 * (.7 + r() * .5), lerp(105, 250, t * .75 + r() * .25) | 0); } });
  // つた: 先のとがった葉が下を向いて重なる
  cell(1, r => { const iv = (x, y, a, l, s) => { g.save(); g.translate(x, y); g.rotate(a); g.fillStyle = `rgb(${s},0,0)`; g.beginPath(); g.moveTo(0, -l * .25); g.quadraticCurveTo(l * .28, -l * .52, l * .5, -l * .22); g.quadraticCurveTo(l * .42, l * .05, l * .20, l * .16); g.quadraticCurveTo(l * .12, l * .45, 0, l * .62); g.quadraticCurveTo(-l * .12, l * .45, -l * .20, l * .16); g.quadraticCurveTo(-l * .42, l * .05, -l * .5, -l * .22); g.quadraticCurveTo(-l * .28, -l * .52, 0, -l * .25); g.fill(); g.strokeStyle = `rgb(${Math.min(255, s + 26)},0,0)`; g.lineWidth = 1.4; g.beginPath(); g.moveTo(0, -l * .2); g.lineTo(0, l * .5); g.stroke(); g.restore(); };
    for (let i = 0; i < 74; i++) { const t = i / 74, a = r() * TAU, d = Math.sqrt(r()) * 96; iv(C / 2 + Math.cos(a) * d, C / 2 - 6 + Math.sin(a) * d, (r() - .5) * 1.1, 34 + r() * 20, lerp(95, 245, t * .7 + r() * .3) | 0); } });
  // 花: 葉のあいだに五弁の花
  cell(2, r => { for (let i = 0; i < 46; i++) { const a = r() * TAU, d = Math.sqrt(r()) * 84; leaf(C / 2 + Math.cos(a) * d, C / 2 + Math.sin(a) * d, r() * TAU, 34, 12, 90 + r() * 110 | 0); }
    for (let i = 0; i < 24; i++) { const a = i * 2.399, d = Math.sqrt(i / 24) * 88, x = C / 2 + Math.cos(a) * d, y = C / 2 + Math.sin(a) * d, R = 17 + r() * 8, s = 170 + r() * 85 | 0, o = r() * TAU; for (let k = 0; k < 5; k++) { const b = o + k / 5 * TAU; g.fillStyle = `rgb(${s - (k % 2) * 16},255,0)`; g.beginPath(); g.ellipse(x + Math.cos(b) * R * .55, y + Math.sin(b) * R * .55, R * .55, R * .40, b, 0, TAU); g.fill(); } g.fillStyle = 'rgb(255,120,0)'; g.beginPath(); g.arc(x, y, R * .24, 0, TAU); g.fill(); } });
  // 穂: 麦
  cell(3, r => { for (let i = 0; i < 26; i++) { const x = C * (.10 + r() * .80), h = C * (.66 + r() * .26), b = (r() - .5) * 46, s = 120 + r() * 80 | 0; g.strokeStyle = `rgb(${s},0,0)`; g.lineWidth = 3; g.beginPath(); g.moveTo(x, C); g.quadraticCurveTo(x, C - h * .6, x + b, C - h); g.stroke(); const a = Math.atan2(b, h * .4); for (let k = 0; k < 9; k++) for (const q of [-1, 1]) leaf(x + b - Math.sin(a) * k * 5, C - h + Math.cos(a) * k * 5.5 + 6, a + q * .5, 15, 5, 170 + r() * 80 | 0); } });
  // 枯れづる
  cell(4, r => { const br = (x, y, a, l, w) => { if (l < 8 || w < .5) return; const X = x + Math.cos(a) * l, Y = y + Math.sin(a) * l; g.strokeStyle = `rgb(${120 + r() * 90 | 0},0,0)`; g.lineWidth = w; g.beginPath(); g.moveTo(x, y); g.quadraticCurveTo((x + X) / 2 + (r() - .5) * l * .5, (y + Y) / 2 + (r() - .5) * l * .5, X, Y); g.stroke(); for (let i = 0; i < 2 + (r() < .4); i++) br(X, Y, a + (r() - .5) * 1.5, l * (.62 + r() * .3), w * .74); }; for (let i = 0; i < 5; i++) br(C * (.2 + r() * .6), C * .97, -Math.PI / 2 + (r() - .5) * .9, 54, 5); });
  // 垂れ枝
  cell(5, r => { for (let i = 0; i < 15; i++) { let x = C * (.08 + .84 * (i + r()) / 15), y = 2, L = C * (.5 + r() * .46), n = L / 9 | 0; for (let k = 0; k < n; k++) { const t = k / n; x += Math.sin(k * .5 + i) * 1.1; y += 9; for (const q of [-1, 1]) leaf(x, y, Math.PI + q * (.75 - t * .3), 19 * (1 - t * .5), 6, 110 + r() * 130 | 0); } } });
  // 小枝
  cell(6, r => { for (let i = 0; i < 7; i++) { let a = i / 7 * TAU + r(), x = C / 2, y = C / 2; for (let k = 0; k < 8; k++) { x += Math.cos(a) * 12; y += Math.sin(a) * 12; a += (r() - .5) * .5; for (const q of [-1, 1]) leaf(x, y, a + Math.PI / 2 + q * .9, 22, 8, 120 + r() * 130 | 0); } } });
  // 紙片: 破れた頁
  cell(7, r => { for (let i = 0; i < 9; i++) { const x = C * (.18 + r() * .64), y = C * (.18 + r() * .64), a = r() * TAU, w = 30 + r() * 26, h = 38 + r() * 26; g.save(); g.translate(x, y); g.rotate(a); g.fillStyle = `rgb(${205 + r() * 50 | 0},255,0)`; g.beginPath(); g.moveTo(-w / 2, -h / 2); for (let k = 0; k <= 5; k++) g.lineTo(-w / 2 + w * k / 5, -h / 2 + r() * 7); g.lineTo(w / 2, h / 2); for (let k = 5; k >= 0; k--) g.lineTo(-w / 2 + w * k / 5, h / 2 - r() * 9); g.fill(); g.strokeStyle = 'rgb(120,255,0)'; g.lineWidth = 1.6; for (let k = 0; k < 5; k++) { g.beginPath(); g.moveTo(-w * .36, -h * .3 + k * h * .14); g.lineTo(w * (.1 + r() * .26), -h * .3 + k * h * .14); g.stroke(); } g.restore(); } });
  // 月桂樹: 細長い葉が枝先へ向かってのび、縁が銀に光る。つけねに黄の粒が少し
  cell(8, r => { const lf = (x, y, a, l, w, s) => { g.save(); g.translate(x, y); g.rotate(a); const sh = q => { g.beginPath(); g.moveTo(0, 0); g.bezierCurveTo(w * q, -l * .20, w * q, -l * .66, 0, -l * (.86 + .14 * q)); g.bezierCurveTo(-w * q, -l * .66, -w * q, -l * .20, 0, 0); g.fill(); }; g.fillStyle = `rgb(${s},0,255)`; sh(1); g.fillStyle = `rgb(${s * .84 | 0},0,0)`; sh(.76); g.strokeStyle = `rgb(${s},0,130)`; g.lineWidth = 1.8; g.beginPath(); g.moveTo(0, 0); g.lineTo(0, -l * .9); g.stroke(); g.restore(); };
    for (let k = 0; k < 3; k++) for (let i = 0; i < 7; i++) { let a = i / 7 * TAU + k * .5 + r() * .5, x = C / 2, y = C / 2; const L = [58, 44, 22][k]; for (let j = 0; j < 4; j++) { const t = j / 3, X = x + Math.cos(a) * L * t, Y = y + Math.sin(a) * L * t; for (const q of j === 3 ? [0] : [-1, 1]) lf(X, Y, a + Math.PI / 2 + q * (.75 - .25 * t) + (r() - .5) * .25, 50 + r() * 16, 13 + r() * 4, lerp(110, 235, k * .3 + r() * .4) | 0); } }
    for (let i = 0; i < 9; i++) { const a = r() * TAU, d = 18 + r() * 52, x = C / 2 + Math.cos(a) * d, y = C / 2 + Math.sin(a) * d; for (let k = 0; k < 3; k++) { g.fillStyle = 'rgb(240,120,0)'; g.beginPath(); g.arc(x + (r() - .5) * 9, y + (r() - .5) * 9, 2.6, 0, TAU); g.fill(); } } });
  const im = g.getImageData(0, 0, cv.width, cv.height), d = im.data; for (let i = 0; i < d.length; i += 4) if (d[i + 3] < 12) { d[i] = 170; d[i + 1] = 0; }
  const t = new THREE.DataTexture(new Uint8Array(d.buffer), cv.width, cv.height); t.generateMipmaps = true; t.minFilter = THREE.LinearMipmapLinearFilter; t.magFilter = THREE.LinearFilter; t.anisotropy = 4; t.needsUpdate = true; return t;
}

const LVERT = /* glsl */`
attribute vec4 aNrm,aCol,aMat; attribute vec2 aUV; varying vec3 vW,vN; varying vec4 vC; varying vec2 vT; flat varying vec2 vQ;
#ifdef INTERIOR
attribute vec4 aLit; varying vec3 vL;
#endif
void main(){
  float id=floor(aMat.x*255.+.5)-32.; float bb=step(15.5,id); float cell=id-bb*16.; vec4 wp=modelMatrix*vec4(position,1.); vec3 n=normalize(mat3(modelMatrix)*aNrm.xyz); vec2 uv=aUV/1024., q; float am=aMat.z*uWind.z; float ph=dot(floor(position*3.),vec3(1.3,2.1,1.7));
  if(bb>.5){ vec2 o=uv*8.; q=sign(o)*.5+.5; float a=h12(position.xz*3.7+position.y)*6.2832+sin(uTime*2.1+ph)*.10*am; float c=cos(a),s=sin(a); o=mat2(c,s,-s,c)*o; vec3 rt=vec3(viewMatrix[0][0],viewMatrix[1][0],viewMatrix[2][0]),up=vec3(viewMatrix[0][1],viewMatrix[1][1],viewMatrix[2][1]),fw=vec3(viewMatrix[0][2],viewMatrix[1][2],viewMatrix[2][2]); wp.xyz+=rt*o.x+up*o.y+fw*length(o)*.18; }
  else { q=uv; float t=(cell>4.5&&cell<5.5)?1.-q.y:(cell>2.5&&cell<3.5)?q.y:.5; float g=texture(uNoise,wp.xz*.012-uWind.xy*uTime*.045).r; wp.xz+=(uWind.xy*(.10+.5*g)+vec2(sin(uTime*1.9+ph),cos(uTime*1.5+ph))*.12)*am*t*t; }
  vW=wp.xyz; vN=n; vC=aCol; vQ=vec2(cell,aMat.y); vT=(vec2(mod(cell,4.),floor(cell/4.))+vec2(q.x*.98+.01,.99-q.y*.98))/vec2(4.,3.);
  #ifdef INTERIOR
  vL=aLit.rgb*aLit.rgb*4.;
  #endif
  gl_Position=projectionMatrix*viewMatrix*wp;
}`;
const LFRAG = /* glsl */`
varying vec3 vW,vN; varying vec4 vC; varying vec2 vT; flat varying vec2 vQ; uniform sampler2D uLeafA; uniform float uNight,uDyn; uniform vec3 uAirUp,uAirDn;
#ifdef INTERIOR
varying vec3 vL;
#endif
void main(){
  vec4 x=texture(uLeafA,vT); float md=max(fwidth(vT.x*4.),fwidth(vT.y*3.))*256.; float a=x.a*(1.+log2(max(md,1.))*.16); if(a<.46) discard; if(uPass>.5) return;
  vec3 v=normalize(uCam-vW),n=normalize(vN); if(vQ.x<2.5&&dot(n,v)<-.35) n=-n; float ao=vC.a; vec3 b=vC.rgb; if(vQ.x>1.5&&vQ.x<2.5) b=mix(vec3(.30,.44,.20),b,step(.5,x.g)); b*=.60+.62*x.r; b=mix(b,vec3(.74,.84,.78)*(.66+.5*x.r),x.b*.9); if(x.g>.3&&x.g<.6) b=vec3(.96,.78,.30); vec3 c=lin(b);
  #ifdef INTERIOR
    vec3 l=vL*1.1+mix(uAirDn,uAirUp,n.y*.5+.5)*ao+pointLights(vW,n,.6)*uDyn;
  #else
    float sh=shadowAt(vW+n*.25,n)*cloudShade(vW); float nl=sat((dot(n,uSunDir)+.42)/1.42); float bk=pow(sat(dot(-v,uSunDir)*.5+.5),3.)*.45; vec3 l=uSunCol*sh*(nl*(ao*.55+.5)+bk*ao)+mix(uAmbGnd,uAmbSky,n.y*.5+.5)*ao*1.06+pointLights(vW,n,.42);
  #endif
  vec3 col=c*l+c*vQ.y*1.8;
  #ifdef FAR
    gl_FragColor=vec4(applyFog(mix(col,toPaper(col,vW,n,v),smoothstep(.18,.8,blankAmt(vW))),mix(uCam,vW,.52)),1.);
  #else
    gl_FragColor=vec4(finish(col,vW,n,v),1.);
  #endif
}`;
export function leafMaterial(kind = 'out') {
  const k = 'leaf_' + kind; if (cache.has(k)) return cache.get(k); if (!ARCH.uLeafA.value) ARCH.uLeafA.value = leafAtlas();
  const m = new THREE.ShaderMaterial({ defines: defs(kind === 'in' ? { INTERIOR: 1 } : kind === 'far' ? { FAR: 1 } : {}), side: THREE.DoubleSide, uniforms: uniforms({ ...own(), uLeafA: ARCH.uLeafA }), vertexShader: HEAD + LVERT, fragmentShader: COMMON + LFRAG }); cache.set(k, m); return m;
}

// ---------- 光の筋・煙(半透明) ----------
export function shaftMaterial(kind = 'in') {
  const key = 'shaft_' + kind; if (cache.has(key)) return cache.get(key);
  const m = new THREE.ShaderMaterial({ defines: defs(kind === 'out' ? { OUTDOOR: 1 } : {}), transparent: true, depthWrite: false, side: THREE.DoubleSide, blending: THREE.AdditiveBlending, uniforms: uniforms(own()),
    vertexShader: HEAD + `attribute vec4 aCol; attribute vec2 aUV; varying vec3 vW,vN; varying vec4 vC; varying vec2 vUv; attribute vec4 aNrm; void main(){ vec4 wp=modelMatrix*vec4(position,1.); vW=wp.xyz; vN=mat3(modelMatrix)*aNrm.xyz; vC=aCol; vUv=aUV/1024.; gl_Position=projectionMatrix*viewMatrix*wp; }`,
    fragmentShader: COMMON + `varying vec3 vW,vN; varying vec4 vC; varying vec2 vUv; uniform float uNight; void main(){ if(uPass>.5) discard; vec3 v=uCam-vW; float d=length(v); v/=d; float f=abs(dot(normalize(vN),v)); f=smoothstep(.0,.85,f); float n=texture(uNoise,vec2(vUv.x*.35,vUv.y*.05)+uTime*vec2(.006,.002)).r*.7+texture(uNoise,vW.xz*.07+vec2(uTime*.01,vW.y*.09-uTime*.012)).g*.5; float a=vC.a*f*smoothstep(.25,.85,n)*smoothstep(.5,4.,d);
    #ifdef OUTDOOR
      a=vC.a*f*f*(.7+.3*n)*smoothstep(2.,14.,d)*uNight*.42; if(a<.002) discard;
    #endif
    gl_FragColor=vec4(lin(vC.rgb)*a*1.35,1.); }` });
  cache.set(key, m); return m;
}
// ---------- 内部の湖(下に置いた映り込みの世界を透かす水面) ----------
export function lakeMaterial() {
  if (cache.has('lake')) return cache.get('lake');
  const m = new THREE.ShaderMaterial({ defines: defs({ INTERIOR: 1 }), transparent: true, depthWrite: false, uniforms: uniforms(own()),
    vertexShader: HEAD + `attribute vec4 aCol,aLit; varying vec3 vW,vL; varying vec4 vC; void main(){ vec4 wp=modelMatrix*vec4(position,1.); vW=wp.xyz; vC=aCol; vL=aLit.rgb*aLit.rgb*4.; gl_Position=projectionMatrix*viewMatrix*wp; }`,
    fragmentShader: COMMON + `varying vec3 vW,vL; varying vec4 vC; uniform vec3 uAirUp; void main(){ if(uPass>.5) discard; vec3 v=uCam-vW; float d=length(v); v/=d; vec2 a=texture(uNoise,vW.xz*.07+uTime*vec2(.010,.007)).rg-.5, b=texture(uNoise,vW.xz*.23-uTime*vec2(.013,-.010)).rg-.5; vec3 n=normalize(vec3((a.x+b.x*.7)*.30,1.,(a.y+b.y*.7)*.30)); float fr=.08+.92*pow(1.-sat(dot(n,v)),2.6); vec3 base=lin(vC.rgb);
      vec3 c=base*(vL*1.2+uAirUp*1.4)+pointLights(vW,n,.4)*base*.5; float ln=texture(uNoise,vec2(vW.x*.10+a.x*.8,vW.z*.34)+uTime*.012).g; float hi=smoothstep(.60,.72,ln+b.x*.35); c+=hi*(vL*.55+uAirUp*.7)*(.25+.75*fr); float al=mix(.90,.26,fr); al=max(al,hi*.35); gl_FragColor=vec4(finish(c,vW,n,v),al); }` });
  cache.set('lake', m); return m;
}
export function smokeMaterial() {
  if (cache.has('smoke')) return cache.get('smoke');
  const m = new THREE.ShaderMaterial({ defines: defs(), transparent: true, depthWrite: false, uniforms: uniforms(own()),
    vertexShader: HEAD + `attribute vec4 aQ; varying vec2 vQ; varying float vA; varying vec3 vW; void main(){ float sd=dot(floor(position),vec3(.37,.11,.71)); float t=fract(aQ.z+uTime*.045+sd); float s=(.22+t*1.5)*aQ.w; vec3 p=position; p.y+=t*(6.5+1.5*sin(sd*9.))*aQ.w; p.xz+=uWind.xy*uWind.z*(t*t*4.6)*aQ.w+vec2(sin(t*5.+sd*7.),cos(t*4.+sd*5.))*.35*t; float a=sd*9.+aQ.z*17.+t*1.2; vec2 q=mat2(cos(a),sin(a),-sin(a),cos(a))*aQ.xy*s; vec3 rt=vec3(viewMatrix[0][0],viewMatrix[1][0],viewMatrix[2][0]),up=vec3(viewMatrix[0][1],viewMatrix[1][1],viewMatrix[2][1]); p+=rt*q.x+up*q.y; vQ=aQ.xy; vA=smoothstep(0.,.10,t)*(1.-t)*(1.-t); vW=p; gl_Position=projectionMatrix*viewMatrix*vec4(p,1.); }`,
    fragmentShader: COMMON + `varying vec2 vQ; varying float vA; varying vec3 vW; void main(){ if(uPass>.5) discard; float r=length(vQ); float n=texture(uNoise,vQ*.13+vW.xy*.02).g; float a=smoothstep(1.,.25,r+(n-.5)*.9)*vA*.62; if(a<.01) discard; vec3 c=(uAmbSky*1.05+uSunCol*.34)*vec3(.86,.85,.88); gl_FragColor=vec4(finish(c,vW,vec3(0.,1.,0.),normalize(uCam-vW)),a); }` }); cache.set('smoke', m); return m;
}
// 煙突の煙: 根もとの位置だけを渡せば、時刻で立ちのぼる
export function makeSmoke(points) {
  const N = 9, pos = [], cor = [], idx = []; let v = 0; for (const [x, y, z, k = 1] of points) for (let i = 0; i < N; i++) { for (const c of [[-1, -1], [1, -1], [1, 1], [-1, 1]]) { pos.push(x, y, z); cor.push(c[0], c[1], i / N, k); } idx.push(v, v + 1, v + 2, v, v + 2, v + 3); v += 4; }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('aQ', new THREE.Float32BufferAttribute(cor, 4)); g.setIndex(idx); g.computeBoundingSphere(); g.boundingSphere.radius += 14;
  const m = new THREE.Mesh(g, smokeMaterial()); m.renderOrder = 70; m.matrixAutoUpdate = false; return m;
}
