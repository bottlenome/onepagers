// アニメ風の塗りの頭(形は tools/hero、作り方は tools/hero/README.md)。2段の塗り、輪郭線、束ごとの影とつや、その場で描く目と口
// 長さは、正面の絵の1px(目の高さが y=0、前が +z)。頭の骨に付けるときに縮める
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, defs } from './glsl.js';
import { CEL } from './chara.js';
import { hex } from './materials.js';

const HEAD_V = COMMON_V.replace('#define PI 3.14159265', '');
// 頭から見たカメラの位置 cp と、向きによる直し。k: 目とまゆを横に広げる割合(手前, 奥), カメラの左右, 口を広げる割合 / mc: 真横で、口先に残す肌の幅
// 斜めでは奥の目を広げ、奥のこめかみを前へ出す。真横では口をほおの側へ広げる。立体として正しいままだと、奥の目も横顔の口も、ほとんど見えない
const VIEW = /* glsl */`
uniform float uJaw, uS, uLineW, uSway; uniform mat4 uNeckM; uniform vec3 uTail, uTailR;
vec3 camIn(){ mat3 m=mat3(modelMatrix); return (transpose(m)*(uCam-modelMatrix[3].xyz))/dot(m[0],m[0]); }
vec3 bend(vec3 p){ float w=smoothstep(-205.,-330.,p.y); return w<=0.?p:mix(p,(uNeckM*vec4(p,1.)).xyz,w); }          // 首の下は、首の骨についていく
`;
const KK = /* glsl */`
vec3 cp=camIn(); float ya=abs(atan(cp.x,cp.z)), yg=smoothstep(0.,.44,ya)*(1.-smoothstep(.9,1.3,ya));
vK=vec4(1.+.03*yg,1.+.18*yg,cp.x,1.+(2.3*uJaw+.9*(1.-smoothstep(.15,.45,uJaw)))*smoothstep(.9,1.5,ya)*(1.-smoothstep(1.7,2.2,ya))); vMc=min(mix(12.,44.,smoothstep(.15,.45,uJaw)),(ya-1.40)*260.);
vec3 q=position; if(q.x*cp.x<0.){ vec2 g=vec2((abs(q.x)-151.)/11.5,(q.y+8.)/60.); q.z+=50.*yg*exp(-dot(g,g))*smoothstep(-20.,10.,q.z); } q.y-=10.*uJaw*smoothstep(-122.,-205.,q.y)*smoothstep(-20.,40.,q.z); q=bend(q);
`;
// 光: 顔の塗りわけが、どこから見ても絵のとおりになるよう、見る人の側の少し上に置く。場所の明るさと色は levelAt でかける
const LIGHT = /* glsl */`vec3 lightIn(vec3 cp){ float a=atan(cp.x,cp.z); return normalize(vec3(.56*max(cos(a),0.)+1.34*sin(a),.50,.62*cos(a)+.06)); }`;
const OUTC = /* glsl */`
${LIGHT}
vec3 ink2lin(vec3 c){ float m=max(c.r,max(c.g,c.b)); c=max(c-vec3(.02,.018,.085)*(1.-smoothstep(0.,.62,m)),0.); return mix(c/12.92,pow((c+.055)/1.055,vec3(2.4)),step(.04045,c)); }          // 仕上げの光のにじみで浮く分を、暗い色だけ先に引く
void put(vec3 c, vec3 K, float dz){ vec3 n=normalize(vWN), v=normalize(uCam-vW), b=ink2lin(c); vec3 o=b*K+b*pointLights(vW,n,.35)*.8; if(uFill.w>.001) o+=b*uFillC*uFill.w*(uAmbSky*.55+uAmbGnd*.4+.03)*smoothstep(-.35,.85,dot(n,uFill.xyz)); gl_FragColor=vec4(endColor(o,n,v,vW,dz,sat(dot(n,v))),1.); }
vec3 place(){ return levelAt(vW,outerShadow(vW)*mix(cloudShade(vW),1.,.35)); }
`;
// 目・まゆ・口の形の表(tools/hero/expr.py)。x ごとの 下, 上, 下, 上。B: その間なら 1
const TABLE = /* glsl */`
uniform sampler2D uForm; uniform vec2 uFormS;
vec4 CV(float u,float r){ return textureLod(uForm,vec2((clamp(u,0.,1.)*(uFormS.x-1.)+.5)/uFormS.x,(r+.5)/uFormS.y),0.); }
float B(vec2 b,float y){ float h=b.y-y, l=b.x-y; return clamp(clamp(h/max(fwidth(h),1e-4)+.5,0.,1.)-clamp(l/max(fwidth(l),1e-4)+.5,0.,1.),0.,1.); }
float EL(vec2 p,vec2 r){ float f=length(p/r)-1.; return clamp(.5-f/max(fwidth(f),1e-4),0.,1.); }
vec2 onFace(vec2 u){ vec2 q=u*vec2(340.,490.)-vec2(170.,240.); float a=abs(q.x), k=q.x*vK.z>0.?vK.x:vK.y; if(q.y>-62.&&a>40.) a=40.+(a-40.)/k; return vec2(sign(q.x)*a,q.y); }
`;
const VARY = 'varying vec3 vW,vWN,vO,vCp; varying vec4 vK,vX; varying float vMc; varying vec2 vU;\n';
const TOV = 'vec4 wp=modelMatrix*vec4(q,1.); vW=wp.xyz; vWN=normalize(mat3(modelMatrix)*normal.xyz); vO=position*uS; vCp=cp; ';
const LINEV = /* glsl */`{ float d=length(wp.xyz-uCam), s=length(modelMatrix[0].xyz), o=uLineW*vX.y*s; vec3 e=(wp.xyz-uCam)/d; vec3 n=normalize(mat3(modelMatrix)*LN); o*=max(1.,uLinePx*d/max(uLineW*s,1e-6)); vThin=min(1.,1.7*uLineW*s/max(uLinePx*d,uLineW*s)*1.0); wp.xyz+=n*o+e*(LP*s+clamp((d-2.2)*.0062,0.,.045)); }`;

// ---- 肌 ----  aux: かげ, 線の太さ, 種類(0 顔 1 あごの下 2 首 3 耳 254 墨の線)
const SKIN_V = `#include <common>\nattribute vec4 aux; attribute vec3 sn;\n${VARY}varying vec3 vN,vP; varying float vThin; ${VIEW}
void main(){ vX=vec4(aux.x/255.,aux.y/120.,aux.z,aux.w/255.); ${KK} vN=normal.xyz; vP=q; vU=uv; ${TOV}
  #ifdef OUTLINE
    if(vX.z>250.){ gl_Position=vec4(0.,0.,2.,1.); return; } vec3 LN=sn; float LP=3.; ${LINEV}
  #else
    if(vX.z>250.) wp.xyz+=normalize(uCam-wp.xyz)*aux.x/8.*length(modelMatrix[0].xyz); vThin=1.;
  #endif
  gl_Position=projectionMatrix*viewMatrix*wp; }`;
const SKIN_F = `${VARY}varying vec3 vN,vP; varying float vThin; uniform float uJaw, uS; uniform vec3 uSkinC, uLineC, uIrisC[3]; uniform vec4 uIr, uLook; uniform float uSide; uniform sampler2D uBang; uniform vec3 uBangR, uBangU; ${CEL} ${OUTC} ${TABLE}
void main(){ float dz=dissolve(vO); if(uPass>.5) return; vec3 K=place();
  #ifdef OUTLINE
    put(mix(uSkinC*vec3(.78,.62,.56),uLineC,vThin),K,dz); return;
  #endif
  if(vX.z>250.){ put(vec3(.17,.10,.11),K,dz); return; }
  vec2 q=onFace(vU); vec3 c=uSkinC; float op=0.; vec3 ink=vec3(.012,0.,0.), pen=vec3(.165,.102,.11), sk=uSkinC;
  if(vX.z<.5){ float a=abs(q.x)/170., y=q.y;
    vec4 n0=CV((q.x+34.)/68.,8.), e9=CV(a,9.), m9=CV((q.x+170.)/340.,10.); c=mix(c,sk*vec3(.94,.906,.878),B(e9.xy,y)); c=mix(c,sk*vec3(.88,.728,.673),B(n0.xy,y)); c=mix(c,pen,B(n0.zw,y)); c=mix(c,sk*vec3(.72,.54,.48),B(e9.zw,y)*step(.15,a)); c=mix(c,sk*vec3(.74,.50,.45),B(m9.xy,y)); c=mix(c,sk*vec3(.80,.62,.56),B(m9.zw,y)*(1.-smoothstep(.02,.2,uJaw)));          // しわ・そばかす・傷・下くちびるの下
   
    float y0=y; y=q.y/(1.+uSide*smoothstep(-115.,10.,vMc));          // 横顔の絵では、目は正面より縦に長い
    { // 目
      vec4 e0=CV(a,0.), e1=CV(a,1.), e2=CV(a,2.), e3=CV(a,3.); op=B(e0.xy,y); float R=uIr.w/26.5;
      vec3 w=mix(vec3(.965,.965,.976),vec3(.753,.761,.839),smoothstep(-.5,.5,y-e0.y+8.)); vec2 p=vec2(q.x-uLook.x,y-uLook.y); p.x-=sign(q.x)*uIr.x; p.y-=uIr.y; float t=clamp((6.*R-p.y)/(uIr.w-3.5),0.,1.); t=t*t*(3.-2.*t);
      w=mix(w,ink,EL(p,uIr.zw)); w=mix(w,mix(uIrisC[0],uIrisC[1],t),EL(p,uIr.zw-vec2(3.5,3.))); w=mix(w,uIrisC[2],EL(p-vec2(0.,-.53*uIr.w),vec2(15.5,6.)*R)); w=mix(w,uIrisC[0]*.5,EL(p-vec2(0.,3.),vec2(13.,14.5)*R*uLook.z));
      vec4 h=CV((p.x+45.)/90.,4.); float g=uLook.w; w=mix(w,vec3(1.,.99,.98),max(B(h.xy,p.y),B(h.zw,p.y))*g); w=mix(w,mix(uIrisC[2],vec3(1.,.98,.95),.7),EL(p-vec2(13.,-11.)*R,vec2(2.8,3.4))*g); c=mix(c,w,op);
      c=mix(c,sk*vec3(.707,.527,.478),B(e3.xy,y)); float k=max(max(B(e0.zw,y),max(B(e1.xy,y),B(e1.zw,y))),max(B(e2.xy,y),B(e2.zw,y))); c=mix(c,ink,k); op=max(op,k); }
    y=y0;
    { // 口。真横に近いほど、ほおの側へ広げ(vK.w)、口先には肌を残す(vMc)。残さないと、歯が前へ飛び出して見える
      float u=(q.x/vK.w+75.)/150., yy=y+150., cx=q.x*sign(vK.z)-vMc, cw=max(fwidth(cx),1e-4), sh=1.-smoothstep(.02,.12,uJaw), cin=max(sh,clamp(cx/cw+.5,0.,1.)), ced=max(sh,clamp((cx-2.6)/cw+.5,0.,1.)); vec4 m0=CV(u,5.), m1=CV(u,6.), m2=CV(u,7.); float in_=B(m0.zw,yy)*ced; c=mix(c,pen,B(m0.xy,yy)*cin);
      vec3 w=vec3(.30,.115,.14); w=mix(w,vec3(.855,.50,.475),B(m1.zw,yy)); w=mix(w,vec3(.965,.965,.972),B(m1.xy,yy)); c=mix(c,w,in_); c=mix(c,pen,max(B(m2.xy,yy)*cin,.8*B(m2.zw,y)*(1.-smoothstep(-90.,-40.,vMc)))); op=max(op,in_); } }
  vec3 N=normalize(vN), P=vP; float s=vX.x, lit=smoothstep(.02,.05,dot(N,lightIn(vCp))+.10);
  if(vX.z<.5){ float zl=P.y>-172.?mix(89.,38.,clamp((P.y+172.)/92.,0.,1.)):mix(194.,89.,clamp((P.y+225.)/53.,0.,1.)); s=max(s,smoothstep(1.,-1.,P.z-zl+9.*(P.y<-84.?1.:smoothstep(-84.,-44.,P.y)))); }          // ほおの横と、あごの下の影
  else if(vX.z>2.5) s=max(s,smoothstep(-.05,0.,.25-dot(N,normalize(vec3(sign(P.x)*.55,.35,.75))))); else if(vX.z>1.5){ s=max(s,smoothstep(-1.,1.,P.y+312.-P.x*1.75)); s=max(s,1.-smoothstep(1.0,.98,atan(N.x,N.z))); }
  if(vX.z<.5){ vec2 b=vec2(dot(P,uBangR),dot(P,uBangU))/340.*.5+.5; s=max(s,smoothstep(.42,.58,texture(uBang,b).r-.7*max(smoothstep(104.,112.,abs(P.x)),step(P.y,-34.)))); }          // 前髪の影
  lit=max(min(lit,1.-s),op); put(c*mix(vec3(.875,.745,.66),vec3(1.),lit),K,dz); }`;
// ---- まゆ ----  前髪ごしに見せるため、別に描く
const BROW_V = `#include <common>\n${VARY}varying float vF,vZ; ${VIEW} void main(){ vX=vec4(0.); ${KK} vU=uv; vZ=position.z; ${TOV} vec3 e=normalize(uCam-wp.xyz); vF=smoothstep(0.,.3,dot(vWN,e)); wp.xyz+=e*110.*length(modelMatrix[0].xyz); gl_Position=projectionMatrix*viewMatrix*wp; }`;
const BROW_F = `${VARY}varying float vF,vZ; uniform vec3 uBrowC; uniform float uSide; ${CEL} ${OUTC} ${TABLE}
void main(){ if(uPass>.5) discard; vec2 q=onFace(vU); if(q.y<0.) discard; q.y-=uSide*26.*smoothstep(-115.,10.,vMc); float sd=smoothstep(-90.,0.,vMc), ax=mix(abs(q.x),22.+(234.-vZ)*1.15,sd);          // 真横では、ひたいの丸みでまゆ頭がかぎ形につぶれるので、奥行きに沿って引く
  float a=B(CV(ax/170.,3.).zw,q.y)*step(0.,ax)*(1.-smoothstep(122.,144.,ax)*smoothstep(-286.,-130.,vMc))*vF*.92; if(a<.02) discard; float dz=dissolve(vO); put(uBrowC,place(),dz); gl_FragColor.a=a*(1.-uDiss); }`;
// ---- 髪 ----  aux: かげ, 線の太さ, 束の番号(254 墨の線 255 結びひも), 根もと→先
const HAIR_V = `#include <common>\nattribute vec4 aux; attribute vec3 sn;\n${VARY}varying vec3 vN,vM,vP; varying float vThin; ${VIEW} uniform vec4 uHatB; uniform vec2 uHatC; uniform vec3 uHatR;
vec3 spin(vec3 p,vec3 r){ float a=length(r); if(a<1e-4) return p; vec3 k=r/a; return p*cos(a)+cross(k,p)*sin(a)+k*dot(k,p)*(1.-cos(a)); }
void main(){ vX=vec4(aux.x/255.,aux.y/120.,aux.z,aux.w/255.); vec3 cp=camIn(); vK=vec4(0.); vMc=0.; vU=uv; vN=normal.xyz; vM=sn; vec3 q=position; vP=q;
if(uHatB.w>0.){ vec3 o=vec3(0.,uHatC), d=(q-o)/uHatR; float e=length(d), k=smoothstep(-uHatB.z,0.,q.y-q.z*uHatB.y-uHatB.x); if(e>1.) q=mix(q,o+(q-o)/e,k); if((aux.z==254.&&k>.3)||aux.z==252.) q=o; }          // かぶりもののふちより上の髪は、その中へ押しこむ
  if(aux.z>199.&&aux.z<250.){ vec3 o=uTailR*pow(vX.w,1.2); q=uTail+spin(q-uTail,o); vN=spin(vN,o); vM=spin(vM,o); }          // 結んだ髪の揺れ: 先ほど大きく
  ${TOV}
  #ifdef OUTLINE
    if(vX.z>250.5) vX.y=1.; else if(vX.z>250.){ gl_Position=vec4(0.,0.,2.,1.); return; } if(aux.z==254.){ gl_Position=vec4(0.,0.,2.,1.); return; } vec3 LN=normal.xyz; float LP=8.; ${LINEV}
  #else
    if(aux.z==254.) wp.xyz+=normalize(uCam-wp.xyz)*aux.x/8.*length(modelMatrix[0].xyz); vThin=1.;
  #endif
  gl_Position=projectionMatrix*viewMatrix*wp; }`;
const HAIR_F = `${VARY}varying vec3 vN,vM,vP; varying float vThin; uniform vec3 uHairC[3], uLineC, uTieC[2]; uniform vec2 uLow; ${CEL} ${OUTC}
float h1(float n){ return fract(sin(n*127.1)*43758.5453); } float saw(float x,float s){ float i=floor(x),f=fract(x),a=h1(i+s),b=h1(i+1.+s),m=.35+.4*h1(i*1.7+s); return f<m?mix(a,0.,f/m):mix(0.,b,(f-m)/(1.-m)); }
void main(){ float dz=dissolve(vO); if(uPass>.5) return; vec3 K=place();
  #ifdef OUTLINE
    put(mix(uHairC[0],uLineC*.75,vThin),K,dz); return;
  #endif
  if(abs(vX.z-254.)<.4){ put(mix(uHairC[1]*.6,vec3(.17,.10,.11),.7),K,dz); return; } bool tie=vX.z>254.5, tail=vX.z>199.&&vX.z<250.; vec3 P=vP, L=lightIn(vCp);
  vec3 n=normalize(normalize(vN)*.42+normalize(vM)*.58); float az=atan(P.x,P.z), fl=clamp(1.-max(60.-P.y,0.)*.0037*smoothstep(1.9,2.3,abs(az)),.2,1.), a2=sign(az)*(3.14159-(3.14159-abs(az))/fl); a2+=sin(P.y*.018+a2*3.)*.015; float z=max(pow(saw(a2*4.1,3.),1.9),pow(saw(a2*7.7,9.),1.7)*.8); if(tie||P.y<uLow.y) z=.3;
  float d=dot(n,L)-.10-(1.-z)*.22*smoothstep(330.,170.,P.y), back=smoothstep(.95,1.5,abs(az)), low=(P.y-uLow.x-10.-(1.-z)*20.+z*190.-60.)/40.; d=min(d,mix(1.,low,back*step(uLow.y,P.y))); if(P.y<uLow.y) d=dot(n,L)-.15; if(tail) d=dot(n,L)+.12-.8*pow(saw(vU.x*2.1+vX.z*3.1,5.),3.)*smoothstep(.0,.4,vX.w);
  float lit=clamp(d/max(fwidth(d),1e-4)+.5,0.,1.)*(1.-step(.5,vX.x)), on=0., id=floor(vX.z+.5), fa=max(fwidth(vU.y),1e-3); if(tie) id=0.;
  if(id>.5&&(P.y>uLow.y||tail)) lit*=1.-clamp((vU.y-1.12+.85*smoothstep(.34,1.,vX.w))/fa+.5,0.,1.);          // 束の、光と反対がわに、先へ行くほど太い影
  if(id>.5){ float s=h1(id*1.37), a=vU.x, e=1.-a*a, y0=230.+20.*(1.-cos(az))*.5+20.*(s-.5)+22.*a*(h1(id*2.1)-.5), up=(1.+38.*saw(a*2.1+s*17.,2.))*e, dn=(9.+62.*pow(saw(a*1.5+s*31.,6.),1.4))*sqrt(max(e,0.)), fy=max(fwidth(P.y),1e-3);          // つや: 束ごとに、下へ長くとがる光
    on=clamp((y0+up-P.y)/fy+.5,0.,1.)*clamp((P.y-y0+dn)/fy+.5,0.,1.)*step(abs(a),.9)*step(.22,h1(id*5.3)); }
  vec3 c=mix(uHairC[0],uHairC[1],lit); c=mix(c,uHairC[2],on*lit); if(tie) c=mix(uTieC[0],uTieC[1],step(.05,d)); put(c,K,dz); }`;

const V = x => ({ value: x }), S = c => { const k = new THREE.Color(c); return new THREE.Vector3(...k.getRGB({}, THREE.SRGBColorSpace) && [k.getRGB({}, THREE.SRGBColorSpace)].map(o => [o.r, o.g, o.b])[0]); }, mix3 = (a, b, k) => a.clone().lerp(b, k), mul = (a, x, y, z) => new THREE.Vector3(a.x * x, a.y * y, a.z * z), lum = a => a.x * .3 + a.y * .59 + a.z * .11;
// 髪の3色(影・地・つや)と、ひとみの3色(上・下・下の光)を、1つの色から作る
export function hairColors(c) { const b = S(c), l = lum(b); return [mul(b, .60, .545, .60 + .08 * (1 - l)), b, mix3(mix3(b, new THREE.Vector3(1, .93, .80), .42), new THREE.Vector3(1, 1, 1), .08 + .1 * l)]; }
export function irisColors(d, l) { const a = S(d), b = S(l), m = Math.max(b.x, b.y, b.z), g = lum(b), v = mix3(new THREE.Vector3(g, g, g), b, 1.35).multiplyScalar(.90 / m).clampScalar(0, 1); return [mul(a, .42, .42, .42), v, mix3(v, new THREE.Vector3(1, .97, .85), .35)]; }
const Lh = new THREE.Vector3(.20, .30, .93).normalize(), LR = new THREE.Vector3(0, 1, 0).cross(Lh).normalize(), LU = Lh.clone().cross(LR);
export class ToonLook {
  // u: 体の材質(CharaLook)の値。点滅・消えかけ・足もとの位置などを、体と共有する
  constructor(u, pal, form, size) {
    this.u = { ...u, uS: V(1), uJaw: V(0), uSide: V(0), uNeckM: V(new THREE.Matrix4()), uSkinC: V(S(pal.skin || '#f9e0cd')), uLineC: V(new THREE.Vector3(.141, .086, .102)), uHairC: V(hairColors(pal.hair)), uIrisC: V(irisColors(...pal.iris)), uBrowC: V(mul(S(pal.brow || pal.hair), .30, .24, .26)), uIr: V(new THREE.Vector4(88, 0, 29, 26.5)), uLook: V(new THREE.Vector4(0, 0, 1, 1)), uForm: V(form), uFormS: V(size), uBang: V(null), uBangR: V(LR), uBangU: V(LU), uHatB: V(new THREE.Vector4(0, 0, 1, 0)), uHatC: V(new THREE.Vector2()), uHatR: V(new THREE.Vector3(1, 1, 1)), uTail: V(new THREE.Vector3()), uTailR: V(new THREE.Vector3()), uLow: V(new THREE.Vector2(0, -150)), uTieC: V([new THREE.Vector3(.50, .36, .20), new THREE.Vector3(.78, .63, .36)]) };
  }
  mat(vs, fs, o = {}) { const { line, w = 1, ...m } = o; return new THREE.ShaderMaterial({ uniforms: uniforms({ ...this.u, uLineW: V(w) }), defines: defs(line ? { OUTLINE: 1 } : {}), vertexShader: HEAD_V + vs, fragmentShader: COMMON + fs, side: line ? THREE.BackSide : THREE.DoubleSide, ...m }); }
  skin(line) { return this.mat(SKIN_V, SKIN_F, { line, w: 2.3 }); } hair(line) { return this.mat(HAIR_V, HAIR_F, { line, w: 2.2 }); } brow() { return this.mat(BROW_V, BROW_F, { transparent: true, depthWrite: false, side: THREE.FrontSide }); }
}
