// 魔物・武器・道具の材質。段のある陰影、墨の輪郭 (顔や服をもつ人物は chara.js)
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, defs } from './glsl.js';

const VERT = /* glsl */`
#include <common>
#include <skinning_pars_vertex>
attribute vec4 aCol,aMat; varying vec3 vW,vN,vO,vR; varying vec4 vC; flat varying vec4 vM; uniform float uOut; uniform vec4 uSquash;
void main(){
  vec3 objectNormal=normalize(normal.xyz);
  #include <skinbase_vertex>
  #include <skinnormal_vertex>
  vec3 transformed=position;
  #include <skinning_vertex>
  mat4 mm=modelMatrix;
  #ifdef USE_INSTANCING
    mm=modelMatrix*instanceMatrix;
  #endif
  vec3 n=normalize(mat3(mm)*objectNormal); vec4 wp=mm*vec4(transformed,1.); vO=position; vR=normalize(normal.xyz); vC=aCol; vM=aMat;
  #ifdef OUTLINE
    float d=length(wp.xyz-uCam); float o=uOut*clamp(d*.30,.42,5.); wp.xyz+=n*o*lineK(d,o); wp.xyz+=(wp.xyz-uCam)/d*clamp((d-2.2)*.0062,0.,.045);   // 離れたら線を奥へ下げる: 薄い布や毛先の裏が、黒い粒になって透けないように
  #endif
  vW=wp.xyz; vN=n; gl_Position=projectionMatrix*viewMatrix*wp;
}`;

const FRAG = /* glsl */`
varying vec3 vW,vN,vO,vR; varying vec4 vC; flat varying vec4 vM;
uniform float uKeep, uOut; uniform vec3 uPal[9]; uniform vec4 uFlash; uniform float uDiss, uToon, uScale, uAlpha; uniform vec4 uGhost; uniform vec3 uUp;
#ifdef HAIR
uniform vec3 uHead;
#endif
vec3 bumpN(vec3 p, vec3 n, float h, float k){ vec3 dx=dFdx(p),dy=dFdy(p); float hx=dFdx(h),hy=dFdy(h); vec3 r1=cross(dy,n),r2=cross(n,dx); float det=dot(dx,r1); vec3 g=sign(det)*(hx*r1+hy*r2); return normalize(abs(det)*n-g*k); }
void main(){
  float dz=1.; 
  if(uDiss>0.){ float q=texture(uNoise,vO.xy*1.7+vO.z*.9).r*.6+texture(uNoise,vO.zy*5.3+vO.x*2.).g*.4; dz=q-uDiss*1.08+.04; if(dz<0.) discard; }
  if(uAlpha<1.&&uPass<.5){ if(fract(52.9829189*fract(dot(gl_FragCoord.xy,vec2(.06711056,.00583715))))>=uAlpha) discard; }      // 近すぎる味方の透かし。影は残す
  if(uPass>.5) return;
  int layer=int(vM.x*255.+.5), slot=int(vM.w*255.+.5); float em=vM.y, gloss=vM.z; vec3 n=normalize(vN); if(!gl_FrontFacing) n=-n; vec3 v=normalize(uCam-vW); float dist=length(uCam-vW);
  vec3 base=lin(vC.rgb); if(slot>0&&slot<9) base=lin(uPal[slot])*(vC.rgb*2.)*(vC.rgb*2.*.5+.5);
  #ifdef OUTLINE
    vec3 oc=base*.14+vec3(.012,.009,.02); oc=mix(base*.62,oc,min(1.,1.7/lineK(dist,uOut*clamp(dist*.30,.42,5.))))*(lum(uAmbSky)*1.3+lum(uSunCol)*.18); if(uDiss>0.) oc=mix(vec3(.02,.015,.03),oc,smoothstep(0.,.12,dz)); oc=mix(oc,uGhost.rgb,uGhost.a); gl_FragColor=vec4(uKeep>.5?applyFog(oc,vW):finish(oc,vW,n,v),1.); return;
  #endif
  float ao=vC.a; vec3 nG=n;
  // 髪: つむじから毛先へ流れる房。すじの谷は暗く、房ごとに丸みをつける
  float hs=0.; vec3 hT=vec3(0.,1.,0.);
  #ifdef HAIR
  if(layer==15){ vec3 q=vO-uHead-vec3(0.,.02,-.010); float hu=atan(q.x,-q.z)/6.2831853, w1=texture(uNoise,vec2(hu*3.,q.y*1.3)).r-.5, w2=texture(uNoise,vec2(hu*7.,q.y*.9+.37)).g-.5, ha=hu*34.+w1*2.6+w2*1.2, hb=hu*113.+w1*5.+w2*4.; float fa=fract(ha), fb=fract(hb), ka=smoothstep(.60,.14,fwidth(ha)), kb=smoothstep(.60,.16,fwidth(hb));
    float ga=smoothstep(.0,.20,.5-abs(fa-.5)), gb=smoothstep(.0,.34,.5-abs(fb-.5)), id=fract(sin(mod(floor(ha),34.)*12.9898)*43758.5453); hT=normalize(uUp-n*dot(uUp,n)+vec3(1e-4)); vec3 hB=normalize(cross(hT,n)); n=normalize(n-hB*((fa-.5)*.75*ka+(fb-.5)*.38*kb)); hs=(fa-.5)*.16*ka+(fb-.5)*.16*kb+w1*.30;
    base=mix(base*base*.80+base*.10,base,(1.-(1.-ga)*.50*ka)*(1.-(1.-gb)*.30*kb))*(.92+.16*id*ka); nG=n; }
  #endif
  if(layer>0&&layer<16){ float sc=(layer==1?2.6:layer==3?1.4:layer==11?1.6:layer==10?1.8:layer==15?2.2:1.8)*uScale; vec4 s=surfTri(vO,vR,float(layer),sc); float k=smoothstep(26.,5.,dist)*(layer==15?.0:1.); base*=mix(1.,s.b*2.12,(layer==10||layer==8||layer==5||layer==6||layer==4?1.:.8)*max(k,.35)); if(layer==1){ float fo=texture(uNoise,vec2(vO.x*1.1+vO.z*.8,vO.y*.62+vO.x*.25),3.2).r*.65+texture(uNoise,vec2(vO.x*2.6-vO.z*1.7,vO.y*1.5),3.2).g*.35; n=bumpN(vW,n,fo,.040*smoothstep(16.,3.,dist)); base*=.93+.14*fo; } nG=n; if(layer!=3) n=bumpN(vW,n,s.b,(layer==1?.0035:layer==10?.05:.016)*k); }
  float bmp=layer==10||layer==8||layer==5||layer==6||layer==4?.6:.15; bmp*=mix(layer==4?.10:.40,1.,smoothstep(.10,.42,abs(dot(nG,uSunDir)-.10))); vec3 nl2=normalize(mix(nG,n,bmp)); float ndl=dot(nl2,uSunDir);          // 光と影のさかいでは凹凸を弱める(木目が、焦げたような黒いざらつきになる)
  float sh=shadowAt(vW,normalize(vN))*mix(cloudShade(vW),1.,.35); float lam=sat(ndl);
  float soft=slot==5?.10:.055; float st=smoothstep(.045,.045+soft*1.6,ndl-(1.-ao)*.18)*.76+smoothstep(.40,.66,ndl)*.24; float lit=mix(lam,st,uToon)*sh;
  vec3 amb=mix(uAmbGnd,uAmbSky,n.y*.42+.58)*mix(.55,1.,ao)*1.03; if(slot==5) amb=mix(amb,vec3(lum(amb)),.5)*vec3(1.42,1.32,1.28); vec3 L=uSunCol*lit+amb+pointLights(vW,n,.35)*mix(.6,1.,ao);
  if(uFill.w>.001) L+=(uAmbSky*.75+uAmbGnd*.55+vec3(.05))*uFillC*smoothstep(-.35,.85,dot(n,uFill.xyz))*uFill.w*mix(.6,1.,ao);
  base=min(base,vec3(.74));   // 白い布が日なたで飛ばないように
  vec3 c=base*L;
  // 肌の境目にうっすら赤み
  if(slot==5){ float t=smoothstep(.0,.16,ndl)*(1.-smoothstep(.16,.42,ndl)); c+=base*vec3(.34,.10,.06)*t*sh*lum(uSunCol)*.30; c*=mix(vec3(1.05,.93,.90),vec3(1.),smoothstep(0.,.6,lit)); }
  vec3 hv=normalize(v+uSunDir); float nh=sat(dot(n,hv)), nv=sat(dot(n,v));
  if(layer==3){ vec3 r=reflect(-v,n); vec3 e=skyBase(normalize(vec3(r.x,abs(r.y)*.8+.05,r.z)))*.85; e=mix(vec3(lum(e)),e,.35); float band=smoothstep(.42,.60,r.y*.5+.5)*.65+smoothstep(.72,.80,r.y*.5+.5)*.35; e*=mix(.26,1.25,band); c=mix(c*.55,base*e*1.7,.62*mix(.6,1.,ao)); c+=uSunCol*(smoothstep(.93,.985,nh)*.55+pow(nh,18.)*.12)*sh*mix(vec3(1.),base,.35)*gloss; }
  else if(layer==15){
  #ifdef HAIR
    float t2=dot(normalize(hT+n*hs),hv); t2=sqrt(max(0.,1.-t2*t2)); c+=(base*.80+.10)*uSunCol*smoothstep(.955,.990,t2)*.46*smoothstep(-.02,.30,ndl)*sh; float t3=dot(normalize(hT+n*(hs-.16)),normalize(v+vec3(0.,.65,0.))); t3=sqrt(max(0.,1.-t3*t3)); c+=(sqrt(base)*.62+base*.25)*uAmbSky*smoothstep(.958,.994,t3)*.92*ao;
  #else
    vec3 T=normalize(uUp-n*dot(uUp,n)+vec3(1e-4)); float str=(texture(uNoise,vec2(atan(vR.x,vR.z)*1.9,vO.y*.7)).g-.5)*.34; float th2=dot(normalize(T+n*str),hv); float sp=pow(sqrt(max(0.,1.-th2*th2)),70.)*smoothstep(-.05,.30,ndl); c+=(base*.9+.10)*uSunCol*sp*.40*sh; float th3=dot(normalize(T+n*(str-.16)),normalize(v+vec3(0.,.65,0.))); c+=(base+.03)*uAmbSky*pow(sqrt(max(0.,1.-th3*th3)),44.)*.34*ao; c*=.90+.20*texture(uNoise,vec2(atan(vR.x,vR.z)*3.1,vO.y*.35)).r;
  #endif
  }
  else c+=uSunCol*sh*pow(nh,mix(9.,70.,gloss))*gloss*gloss*.42*(slot==5?.5:1.);
  float rim=pow(1.-nv,3.4); c+=(uAmbSky*.55+uSunCol*.30*sh*sat(dot(-v,uSunDir)*.6+.45))*rim*smoothstep(-.55,.35,n.y+.25)*mix(.45,1.,ao)*(base*.55+.13);
  c+=base*em*3.2;
  c=mix(c,uFlash.rgb,uFlash.a); if(uGhost.a>0.){ vec3 g=uGhost.rgb*(.35+1.5*pow(1.-nv,1.7))+c*.18; c=mix(c,g,uGhost.a); }
  if(uDiss>0.) c=mix(vec3(.02,.015,.035),c,smoothstep(0.,.10,dz)*(1.-uDiss*.6));
  gl_FragColor=vec4(uKeep>.5?applyFog(c,vW):finish(c,vW,n,v),1.);
}`;

const V3 = (x, y, z) => new THREE.Vector3(x, y, z), V4 = (x, y, z, w) => new THREE.Vector4(x, y, z, w);
export const hex = h => { const n = parseInt(h.replace('#', ''), 16); return V3((n >> 16) / 255, (n >> 8 & 255) / 255, (n & 255) / 255); };
const SLOT = ['', 'main', 'sub', 'trim', 'hair', 'skin', 'leather', 'metal', 'glow'];
const DEF = { main: '#8a8f9c', sub: '#5a5f6e', trim: '#d9b36a', hair: '#5a4334', skin: '#f1cbb0', leather: '#6b4a32', metal: '#b9bec8', glow: '#8fe8ff' };

export class Look {      // 1体ぶんの見た目(uniform のあつまり)
  constructor(pal = {}, o = {}) {
    const p = { ...DEF, ...pal }; this.u = { uPal: { value: SLOT.map(k => k ? hex(p[k]) : V3(1, 1, 1)) }, uFlash: { value: V4(0, 0, 0, 0) }, uDiss: { value: 0 }, uKeep: { value: 0 }, uToon: { value: o.toon ?? 1 }, uScale: { value: o.scale ?? 1 }, uAlpha: { value: 1 }, uGhost: { value: V4(0, 0, 0, 0) }, uUp: { value: V3(0, 1, 0) }, uOut: { value: o.outline ?? .0024 }, uSquash: { value: V4(0, 0, 0, 0) }, uHead: { value: V3(0, 0, 0) } };       // uHead: 頭の中心。髪のすじは、ここから流れる
    this.o = o;
  }
  pal(p) { for (const k in p) { const i = SLOT.indexOf(k); if (i > 0) this.u.uPal.value[i].copy(hex(p[k])); } return this; }
  material(outline) {
    const def = {}; if (this.o.hair) def.HAIR = 1; if (outline) def.OUTLINE = 1;
    return new THREE.ShaderMaterial({ uniforms: uniforms(this.u), defines: defs(def), vertexShader: COMMON_V.replace('#define PI 3.14159265', '') + VERT, fragmentShader: COMMON + SURF + FRAG, side: outline ? THREE.BackSide : this.o.double ? THREE.DoubleSide : THREE.FrontSide });
  }
}
