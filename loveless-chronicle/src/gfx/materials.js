// 人物・建物・道具の材質。段のある陰影、墨の輪郭、数式で描く顔
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, defs } from './glsl.js';

const FACE = /* glsl */`
uniform vec3 uFaceC; uniform vec4 uEyeO, uEyeS, uBrow, uMouth, uFaceX; uniform vec3 uIris[2]; uniform vec3 uLine; uniform float uTear;
// uEyeO: 左の開き, 右の開き, 視線x, 視線y / uEyeS: 幅, 高さ, つり上がり, 笑い目
// uBrow: 高さ, 角度, そり, 太さ / uMouth: 幅, 口角, 開き, 高さ / uFaceX: 頬の赤み, しわ, 傷, 光のない目
vec4 faceTex(vec3 skin, vec2 p){
  float px=max(fwidth(p.x)+fwidth(p.y),1e-5)*.75; vec3 c=skin; float spec=0.; float sd=p.x>0.?1.:-1.; vec2 q=vec2(abs(p.x),p.y); float open=sd>0.?uEyeO.x:uEyeO.y; vec3 line=uLine;
  // 頬
  float bl=exp(-dot((q-vec2(.0475,-.0385))/vec2(.0165,.0095),(q-vec2(.0475,-.0385))/vec2(.0165,.0095))); c=mix(c,c*vec3(1.05,.66,.62),bl*uFaceX.x*.62);
  // 目
  float w=uEyeS.x,h=uEyeS.y; vec2 e=q-vec2(.0355,-.0105); float ct=cos(uEyeS.z),st=sin(uEyeS.z); e=mat2(ct,-st,st,ct)*e; float u=e.x/w, y=e.y/h; float uu=clamp(u,-1.,1.);
  float U=.60*pow(max(0.,1.-pow(abs(uu*.98-.02),2.5)),.72)+.06*uu, L=-.50*pow(max(0.,1.-pow(abs(uu),2.9)),.85)+.05*uu; float cl=-.20*(1.-uu*uu)+.04*uu; float hp=.30*(1.-uu*uu)-.12; float shut=mix(cl,hp,uEyeS.w); 
  float U2=mix(shut,U,open), L2=mix(shut-.02,L+uEyeS.w*.30*(1.-uu*uu),smoothstep(0.,.5,open)); float ph=px/h; float ins=smoothstep(-ph,ph,min(U2-y,y-L2))*smoothstep(1.0+px/w,1.0-px/w,abs(u));
  vec3 wh=vec3(.955,.94,.945); wh*=mix(1.,.70,smoothstep(.30,.0,U2-y)); vec2 g=vec2((e.x*sd-uEyeO.z*.0042)*sd+.0006, e.y-uEyeO.w*.0032+.0004)/vec2(.0128,.0162); float r=length(g); float pi=px/.0128;
  vec3 ir=mix(uIris[1],uIris[0],smoothstep(-.75,.55,g.y+.18*sin(atan(g.x,-g.y)*7.)*.25)); ir=mix(ir,ir*1.55+.08,exp(-dot((g-vec2(0.,-.52))/vec2(.55,.34),(g-vec2(0.,-.52))/vec2(.55,.34)))*.9); ir=mix(ir,uIris[0]*.42,smoothstep(.76,.93,r)); float pu=smoothstep(.40+pi,.40-pi,length(g/vec2(.88,1.08))); ir=mix(ir,uIris[0]*.16,pu); ir*=mix(1.,.55,smoothstep(.42,.0,U2-y));
  vec3 ey=mix(wh,ir,smoothstep(1.+pi,1.-pi,r)); float dead=uFaceX.w; float h1=smoothstep(.27+pi,.27-pi,length((g*vec2(sd,1.)-vec2(-.34,.42))/vec2(.95,1.1))), h2=smoothstep(.13+pi,.13-pi,length(g*vec2(sd,1.)-vec2(.36,-.40))); ey=mix(ey,vec3(1.),max(h1,h2*.8)*(1.-dead)); ey=mix(ey,vec3(dot(ey,vec3(.33)))*.72,dead*.65); spec=ins*max(h1,h2*.7)*(1.-dead);
  c=mix(c,ey,ins);
  // まつげ・二重・下まつげ
  float th=(.055+.085*smoothstep(-.9,.8,u))*mix(1.35,1.,open)*(uEyeS.x/.0240); float ex=1.10; float lu=clamp(u,-1.,ex); float tail=max(0.,u-.86); float yu=U2+tail*.55*(1.-uEyeS.w); float lash=smoothstep(-ph,ph,min(y-(yu-.030),yu+th*(1.-smoothstep(.86,1.16,u))-y))*smoothstep(1.17,1.15,u)*smoothstep(-1.03,-.96,u); c=mix(c,line,lash*.96);
  float lo=smoothstep(.030+ph,.030-ph*.2,abs(y-L2+.012))*smoothstep(-.35,.35,u)*smoothstep(1.02,.86,u)*.62*open; c=mix(c,mix(line,skin*.5,.35),lo);
  float cr=smoothstep(.022+ph,.0,abs(y-(max(U2,U*.55+shut*.2)+th+.115)))*smoothstep(-.75,-.2,u)*smoothstep(1.05,.65,u)*.42; c=mix(c,skin*vec3(.62,.46,.44),cr);
  // 眉
  vec2 b=q-vec2(.0370,.0205+uBrow.x); float bx=b.x/.0225; float by=b.y-uBrow.y*b.x*1.0-uBrow.z*(1.-bx*bx)*.0042; float bt=uBrow.w*(1.-smoothstep(-.2,1.05,bx)*.72)*smoothstep(-1.02,-.80,bx); float bw=smoothstep(px,-px,abs(by)-bt)*smoothstep(1.03,.97,abs(bx)); c=mix(c,line*1.12,bw*.92);
  // 鼻と口
  float ns=exp(-dot((p-vec2(.0,-.0445))/vec2(.0062,.0021),(p-vec2(.0,-.0445))/vec2(.0062,.0021))); c*=mix(vec3(1.),vec3(.76,.60,.58),ns*.55);
  float mx=p.x/uMouth.x; float my=-.0685+uMouth.w+uMouth.y*.0085*(mx*mx-.35); float mo=uMouth.z*.0140*sqrt(max(0.,1.-mx*mx)); vec2 m=vec2(p.x,p.y-my); float up=mo*.30,dn=mo*.85; float in2=smoothstep(-px,px,min(up-m.y,m.y+dn))*step(abs(mx),1.)*step(.02,uMouth.z); vec3 mc=mix(vec3(.36,.10,.12),vec3(.80,.36,.36),smoothstep(-dn*.25,-dn*.85,m.y)); mc=mix(mc,vec3(.95,.93,.92),smoothstep(up*.0,up*.55,m.y)*step(.3,uMouth.z)); c=mix(c,mc,in2);
  float lt=.00105+.0005*(1.-mx*mx); float ml=smoothstep(px,-px*.4,abs(m.y-(m.y>0.?up:-dn)*step(.02,uMouth.z))-lt*.62)*smoothstep(1.03,.96,abs(mx)); c=mix(c,skin*vec3(.44,.20,.20),ml*.88); float ll=exp(-pow((p.y-my+dn+.0095)/.0024,2.))*smoothstep(.8,.2,abs(mx)); c*=1.-ll*.13;
  // 涙: 下まぶたにたまる光と、頬をつたう一すじ
  if(uTear>.01){ float pool=ins*smoothstep(L2+.34,L2+.04,y); c=mix(c,vec3(.95,.97,1.),pool*.6*uTear); spec=max(spec,pool*.30*uTear); vec2 t=q-vec2(.0385,-.0105); float ty=-t.y-h*.46; float T=fract(uTime*.15+sd*.21+.3), len=.046*smoothstep(0.,.62,T), wob=.0010*sin(ty*170.+sd*2.); float wd=.00115+.00035*sin(ty*130.+1.);
    float sr=smoothstep(wd+px,wd-px*.4,abs(t.x-wob))*step(0.,ty)*smoothstep(len+.002,len-.003,ty); float bd=smoothstep(.0024+px,.0024-px,length(vec2(t.x-wob,(ty-len)*.78))); float a=max(sr*.62,bd)*smoothstep(1.,.80,T)*uTear; c=mix(c,mix(c*1.12+.08,vec3(.96,.985,1.),.58),a); spec=max(spec,bd*.55*uTear*smoothstep(1.,.80,T)); }
  // しわ・傷
  if(uFaceX.y>0.){ float w1=smoothstep(.0011+px,.0,abs((q.x-.0225)-(-.045-p.y)*.55))*smoothstep(-.078,-.060,p.y)*smoothstep(-.036,-.046,p.y); float w2=smoothstep(.0010+px,.0,abs(length((q-vec2(.040,-.004))*vec2(.82,1.))-.0262))*smoothstep(-.012,-.022,p.y)*step(p.y,-.010); float w3=smoothstep(.0010+px,.0,abs(p.y-.063-.004*cos(p.x*60.)))*smoothstep(.042,.02,q.x)+smoothstep(.0010+px,.0,abs(p.y-.054-.003*cos(p.x*70.)))*smoothstep(.034,.015,q.x); c*=1.-min(1.,w1+w2*.7+w3*.7)*.38*uFaceX.y; }
  if(uFaceX.z>0.){ float s1=smoothstep(.0014+px,.0004,abs(p.x-.044-(p.y+.01)*.22+.0012*sin(p.y*420.)))*smoothstep(-.052,-.046,p.y)*smoothstep(.040,.034,p.y); c=mix(c,skin*vec3(.72,.44,.42),s1*uFaceX.z*(1.-ins)); }
  return vec4(c,spec);
}`;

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
    float d=length(wp.xyz-uCam); wp.xyz+=n*uOut*clamp(d*.30,.42,5.)*(aMat.x*255.>15.5&&aMat.x*255.<16.5?.8:1.); wp.xyz+=(wp.xyz-uCam)/d*clamp((d-2.2)*.0062,0.,.045);   // 離れたら線を奥へ下げる: 薄い布や毛先の裏が、黒い粒になって透けないように
  #endif
  vW=wp.xyz; vN=n; gl_Position=projectionMatrix*viewMatrix*wp;
}`;

const FRAG = /* glsl */`
varying vec3 vW,vN,vO,vR; varying vec4 vC; flat varying vec4 vM;
uniform float uKeep; uniform vec3 uPal[9]; uniform vec4 uFlash; uniform float uDiss, uToon, uScale, uAlpha; uniform vec4 uGhost; uniform vec3 uUp;
#ifdef FACE
${FACE}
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
    vec3 oc=base*.14+vec3(.012,.009,.02); oc*=lum(uAmbSky)*1.3+lum(uSunCol)*.18; if(uDiss>0.) oc=mix(vec3(.02,.015,.03),oc,smoothstep(0.,.12,dz)); oc=mix(oc,uGhost.rgb,uGhost.a); gl_FragColor=vec4(uKeep>.5?applyFog(oc,vW):finish(oc,vW,n,v),1.); return;
  #endif
  float ao=vC.a; float isFace=0.,hl=0.; vec3 nG=n;
  #ifdef FACE
    if(layer==16){ vec2 fp=vO.xy-uFaceC.xy; if(vO.z>uFaceC.z+.028){ vec4 f=faceTex(base,fp); hl=f.a; base=f.rgb; isFace=1.; } }
  #endif
  // 髪: つむじから毛先へ流れる房。すじの谷は暗く、房ごとに丸みをつける
  float hs=0.; vec3 hT=vec3(0.,1.,0.);
  #ifdef FACE
  if(layer==15){ vec3 q=vO-uFaceC-vec3(0.,.02,-.010); float hu=atan(q.x,-q.z)/6.2831853, w1=texture(uNoise,vec2(hu*3.,q.y*1.3)).r-.5, w2=texture(uNoise,vec2(hu*7.,q.y*.9+.37)).g-.5, ha=hu*34.+w1*2.6+w2*1.2, hb=hu*113.+w1*5.+w2*4.; float fa=fract(ha), fb=fract(hb), ka=smoothstep(.60,.14,fwidth(ha)), kb=smoothstep(.60,.16,fwidth(hb));
    float ga=smoothstep(.0,.20,.5-abs(fa-.5)), gb=smoothstep(.0,.34,.5-abs(fb-.5)), id=fract(sin(mod(floor(ha),34.)*12.9898)*43758.5453); hT=normalize(uUp-n*dot(uUp,n)+vec3(1e-4)); vec3 hB=normalize(cross(hT,n)); n=normalize(n-hB*((fa-.5)*.75*ka+(fb-.5)*.38*kb)); hs=(fa-.5)*.16*ka+(fb-.5)*.16*kb+w1*.30;
    base=mix(base*base*.80+base*.10,base,(1.-(1.-ga)*.50*ka)*(1.-(1.-gb)*.30*kb))*(.92+.16*id*ka); nG=n; }
  #endif
  if(layer>0&&layer<16){ float sc=(layer==1?2.6:layer==3?1.4:layer==11?1.6:layer==10?1.8:layer==15?2.2:1.8)*uScale; vec4 s=surfTri(vO,vR,float(layer),sc); float k=smoothstep(26.,5.,dist)*(layer==15?.0:1.); base*=mix(1.,s.b*2.12,(layer==10||layer==8||layer==5||layer==6||layer==4?1.:.8)*max(k,.35)); if(layer==1){ float fo=texture(uNoise,vec2(vO.x*1.1+vO.z*.8,vO.y*.62+vO.x*.25),3.2).r*.65+texture(uNoise,vec2(vO.x*2.6-vO.z*1.7,vO.y*1.5),3.2).g*.35; n=bumpN(vW,n,fo,.040*smoothstep(16.,3.,dist)); base*=.93+.14*fo; } nG=n; if(layer!=3) n=bumpN(vW,n,s.b,(layer==1?.0035:layer==10?.05:.016)*k); }
  vec3 nl2=normalize(mix(nG,n,layer==10||layer==8||layer==5||layer==6||layer==4?.6:.15)); if(isFace>.5) nl2=normalize(vec3(n.x,n.y*.28+.10,n.z)); float ndl=dot(nl2,uSunDir); float sh=shadowAt(vW,normalize(vN))*mix(cloudShade(vW),1.,.35); float lam=sat(ndl);
  float soft=layer==16||slot==5?.10:.055; float st=smoothstep(.045,.045+soft*1.6,ndl-(1.-ao)*.18)*.76+smoothstep(.40,.66,ndl)*.24; float lit=mix(lam,st,uToon)*sh; if(isFace>.5) lit=smoothstep(-.06,.10,ndl)*(.80+.20*smoothstep(.1,.7,ndl))*sh;
  vec3 amb=mix(uAmbGnd,uAmbSky,n.y*.42+.58)*mix(.55,1.,ao)*1.03; if(slot==5) amb=mix(amb,vec3(lum(amb)),.5)*vec3(1.42,1.32,1.28); vec3 L=uSunCol*lit+amb+pointLights(vW,n,.35)*mix(.6,1.,ao);
  if(uFill.w>.001) L+=(uAmbSky*.75+uAmbGnd*.55+vec3(.05))*uFillC*smoothstep(-.35,.85,dot(isFace>.5?normalize(vec3(n.x,n.y*.4,n.z)):n,uFill.xyz))*uFill.w*mix(.6,1.,ao);
  if(isFace<.5) base=min(base,vec3(.74));   // 白い布が日なたで飛ばないように
  vec3 c=base*L;
  // 肌の境目にうっすら赤み
  if(slot==5){ float t=smoothstep(.0,.16,ndl)*(1.-smoothstep(.16,.42,ndl)); c+=base*vec3(.34,.10,.06)*t*sh*lum(uSunCol)*.30; c*=mix(vec3(1.05,.93,.90),vec3(1.),smoothstep(0.,.6,lit)); }
  vec3 hv=normalize(v+uSunDir); float nh=sat(dot(n,hv)), nv=sat(dot(n,v));
  if(layer==3){ vec3 r=reflect(-v,n); vec3 e=skyBase(normalize(vec3(r.x,abs(r.y)*.8+.05,r.z)))*.85; e=mix(vec3(lum(e)),e,.35); float band=smoothstep(.42,.60,r.y*.5+.5)*.65+smoothstep(.72,.80,r.y*.5+.5)*.35; e*=mix(.26,1.25,band); c=mix(c*.55,base*e*1.7,.62*mix(.6,1.,ao)); c+=uSunCol*(smoothstep(.93,.985,nh)*.55+pow(nh,18.)*.12)*sh*mix(vec3(1.),base,.35)*gloss; }
  else if(layer==15){
  #ifdef FACE
    float t2=dot(normalize(hT+n*hs),hv); t2=sqrt(max(0.,1.-t2*t2)); c+=(base*.80+.10)*uSunCol*smoothstep(.955,.990,t2)*.46*smoothstep(-.02,.30,ndl)*sh; float t3=dot(normalize(hT+n*(hs-.16)),normalize(v+vec3(0.,.65,0.))); t3=sqrt(max(0.,1.-t3*t3)); c+=(sqrt(base)*.62+base*.25)*uAmbSky*smoothstep(.958,.994,t3)*.92*ao;
  #else
    vec3 T=normalize(uUp-n*dot(uUp,n)+vec3(1e-4)); float str=(texture(uNoise,vec2(atan(vR.x,vR.z)*1.9,vO.y*.7)).g-.5)*.34; float th2=dot(normalize(T+n*str),hv); float sp=pow(sqrt(max(0.,1.-th2*th2)),70.)*smoothstep(-.05,.30,ndl); c+=(base*.9+.10)*uSunCol*sp*.40*sh; float th3=dot(normalize(T+n*(str-.16)),normalize(v+vec3(0.,.65,0.))); c+=(base+.03)*uAmbSky*pow(sqrt(max(0.,1.-th3*th3)),44.)*.34*ao; c*=.90+.20*texture(uNoise,vec2(atan(vR.x,vR.z)*3.1,vO.y*.35)).r;
  #endif
  }
  else c+=uSunCol*sh*pow(nh,mix(9.,70.,gloss))*gloss*gloss*.42*(slot==5?.5:1.);
  float rim=pow(1.-nv,3.4); c+=(uAmbSky*.55+uSunCol*.30*sh*sat(dot(-v,uSunDir)*.6+.45))*rim*smoothstep(-.55,.35,n.y+.25)*mix(.45,1.,ao)*(base*.55+.13)*(isFace>.5?.45:1.);
  c+=base*em*3.2; if(isFace>.5) c=mix(c,vec3(1.35)*(L*.55+.25),hl*.9);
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
    const p = { ...DEF, ...pal }; this.u = { uPal: { value: SLOT.map(k => k ? hex(p[k]) : V3(1, 1, 1)) }, uFlash: { value: V4(0, 0, 0, 0) }, uDiss: { value: 0 }, uKeep: { value: 0 }, uToon: { value: o.toon ?? 1 }, uScale: { value: o.scale ?? 1 }, uAlpha: { value: 1 }, uGhost: { value: V4(0, 0, 0, 0) }, uUp: { value: V3(0, 1, 0) }, uOut: { value: o.outline ?? .0024 }, uSquash: { value: V4(0, 0, 0, 0) },
      uFaceC: { value: V3(0, 0, 0) }, uEyeO: { value: V4(1, 1, 0, 0) }, uEyeS: { value: V4(.0235, .0265, .10, 0) }, uBrow: { value: V4(0, -.06, 1, .0021) }, uMouth: { value: V4(.0150, .4, 0, 0) }, uFaceX: { value: V4(.35, 0, 0, 0) }, uTear: { value: 0 }, uIris: { value: [hex('#2f4a7c'), hex('#7fb4e6')] }, uLine: { value: hex('#2a1f24') } };
    this.o = o;
  }
  pal(p) { for (const k in p) { const i = SLOT.indexOf(k); if (i > 0) this.u.uPal.value[i].copy(hex(p[k])); } return this; }
  material(outline) {
    const def = {}; if (this.o.face) def.FACE = 1; if (outline) def.OUTLINE = 1;
    return new THREE.ShaderMaterial({ uniforms: uniforms(this.u), defines: defs(def), vertexShader: COMMON_V.replace('#define PI 3.14159265', '') + VERT, fragmentShader: COMMON + SURF + FRAG, side: outline ? THREE.BackSide : this.o.double ? THREE.DoubleSide : THREE.FrontSide });
  }
}
