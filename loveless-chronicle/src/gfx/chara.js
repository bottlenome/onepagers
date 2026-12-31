// 人物専用の材質。段のある陰影、色のついた影と輪郭、髪の輪、布の縁かざり、立体の顔
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, SURF, defs } from './glsl.js';
import { hex } from './materials.js';

const HEAD_V = COMMON_V.replace('#define PI 3.14159265', '');
// 光の強さ(場所ごと)と、段のある陰影の共通部分
const CEL = /* glsl */`
uniform float uOut; float lineC(){ float d=length(vW-uCam); return min(1.,1.7/lineK(d,uOut*clamp(d*.30,.36,5.))); }          // 輪郭線の濃さ
uniform vec4 uFlash; uniform float uDiss, uAlpha, uKeep; uniform vec4 uGhost; uniform vec4 uBase;   // uBase: 足もとの位置と背の高さ
// 自分の体で自分に影を落とさないよう、体を包む筒の外まで光をさかのぼってから影を調べる
float outerShadow(vec3 p){ vec3 L=uSunDir; float t=min((uBase.y+uBase.w+.12-p.y)/max(L.y,.02),.62/max(length(L.xz),.02)); return shadowAt(vec3(mix(uBase.x,p.x,.35),p.y,mix(uBase.z,p.z,.35))+L*max(t,.1),L); }
// 人に当たる光: 日なたと日かげの明るさ。1 で、色がそのままの明るさに見える。色みは少しだけ景色に寄せる
vec3 levelAt(vec3 wp, float sh){ vec3 A=mix(uAmbGnd,uAmbSky,.62), E=mix(A*1.35+uSunCol*.20,uSunCol*.92+A,sh); float l=max(lum(E),1e-3), k=max(1.04*(1.-exp(-1.95*l)),.30); return mix(vec3(1.),E/l,.24)*k; }
// 仕上げの明るさ曲線で色があせないよう、先に逆算しておく
vec3 show(vec3 t){ t=max(t,0.); vec3 lo=.24*pow(t/.24,vec3(1./1.14)), hi=.544-log(max(vec3(.10),1.-t)/.456)/2.193; return mix(mix(lo,t,step(.24,t)),hi,step(.544,t)); }
vec3 celDir(){ return normalize(vec3(uSunDir.x,clamp(uSunDir.y,.12,.62)*.9,uSunDir.z)); }
vec3 endColor(vec3 c, vec3 n, vec3 v, vec3 p, float dz, float nv){
  { float m=max(c.r,max(c.g,c.b)); if(m>.88) c*=(.88+.12*(1.-exp((.88-m)/.12)))/m; }          // 灯りが重なっても、色みと陰を残したまま頭打ちにする(白く飛ぶと、顔が平らに見える)
  c=show(c); c=mix(c,uFlash.rgb,uFlash.a); if(uGhost.a>0.){ vec3 g=uGhost.rgb*(.35+1.5*pow(1.-nv,1.7))+c*.18; c=mix(c,g,uGhost.a); }
  if(uDiss>0.) c=mix(vec3(.02,.015,.035),c,smoothstep(0.,.10,dz)*(1.-uDiss*.6)); return uKeep>.5?applyFog(c,p):finish(c,p,n,v); }
float dissolve(vec3 o){ float dz=1.; if(uDiss>0.){ float q=texture(uNoise,o.xy*1.7+o.z*.9).r*.6+texture(uNoise,o.zy*5.3+o.x*2.).g*.4; dz=q-uDiss*1.08+.04; if(dz<0.) discard; }
  if(uAlpha<1.&&uPass<.5){ if(fract(52.9829189*fract(dot(gl_FragCoord.xy,vec2(.06711056,.00583715))))>=uAlpha) discard; } return dz; }
`;
const OUTV = /* glsl */`
  // 輪郭線: 近くでは細く、離れても消えない太さ。離れたら奥へ下げて、薄い布の裏が黒い粒にならないように
  vec3 lineOut(vec3 p, vec3 n, float w){ float d=length(p-uCam); float o=uOut*clamp(d*.30,.36,5.); o*=w*lineK(d,o); vec3 e=(p-uCam)/d, s=n-e*dot(n,e); float l=length(s); p+=n*o+s/max(l,.2)*max(uLineHard*uLinePx*d*smoothstep(.02,.30,w)-o*l,0.); return p+(p-uCam)/d*clamp((d-2.2)*.0062,0.,.045); }
`;

// ---- 顔 ----
const FACE_V = /* glsl */`
#include <common>
attribute vec4 aOut,aCol; attribute float aLay; varying vec3 vW,vN,vO; varying vec2 vUv; varying vec4 vC; flat varying float vL; varying vec3 vVo; uniform float uOut; uniform mat3 uHeadI; uniform float uOver;
${OUTV}
void main(){
  vec4 wp=modelMatrix*vec4(position,1.); vN=normalize(mat3(modelMatrix)*normal.xyz); vO=position; vUv=uv*.12; vC=aCol; vL=aLay;
  #ifdef OUTLINE
    wp.xyz=lineOut(wp.xyz,normalize(mat3(modelMatrix)*aOut.xyz),aOut.w*.80); wp.xyz+=normalize(wp.xyz-uCam)*.0035*smoothstep(.45,.0,aOut.w);
  #endif
  vW=wp.xyz; vVo=uHeadI*(uCam-wp.xyz); gl_Position=projectionMatrix*viewMatrix*wp;
  #ifndef OUTLINE
    // 眉とまつ毛は前髪ごしに見せる(正面から見たときだけ、少し手前へ)
    if((aLay>1.5&&aLay<3.5)&&uPass<.5){ float f=smoothstep(.25,.6,normalize(vVo).z)*uOver*(aLay>2.5?1.:.55); vec4 q=projectionMatrix*viewMatrix*vec4(wp.xyz+normalize(uCam-wp.xyz)*f,1.); gl_Position.z=q.z/q.w*gl_Position.w; }
  #endif
}`;
const FACE_F = /* glsl */`
varying vec3 vW,vN,vO; varying vec2 vUv; varying vec4 vC; flat varying float vL; varying vec3 vVo;
uniform sampler2D uFaceT, uHairT; uniform vec3 uPal[9], uIris[2], uLine, uBrowC; uniform mat3 uHeadI; uniform vec4 uGaze, uMakeup, uEyeP; uniform float uTear, uHairS, uStone; uniform vec4 uLids, uMouth, uEyeC;
// uMouth: 口の高さ, 半分の幅, くちびるの色, ほほの赤み / uEyeC: 目の中心xy, 目もとの影, ほお骨の陰
// uGaze: 視線xy, ひとみの大きさ, 光のない目 / uMakeup: ほほ, しわ, 傷, 口紅 / uEyeP: ひとみの半径xy, 目の横幅, 上のまつ毛の厚み
${CEL}
vec3 skinShade(vec3 s){ return s*mix(vec3(.80,.54,.54),vec3(.92,.715,.725),smoothstep(.10,.75,lum(s))); }
vec3 iris(vec2 p, float side, float up, vec3 V, out float gl){
  // p: 目の中心からの位置(m)。奥まった面に描いたように、見る向きでずらす
  vec2 gz=vec2(uGaze.x*side*.0046-.0018,uGaze.y*.0036+.0002); vec2 q=p-gz; vec2 par=V.xy/max(V.z,.35)*vec2(side,1.); vec2 qi=q+par*.0011; vec2 R=uEyeP.xy; vec2 g=qi/R; float r=length(g), y=g.y, px=fwidth(p.y)/R.y*1.1+1e-4; gl=0.;
  // 上は濃い影、下へ向けて明るい。まん中は二色を合わせて濃くした色。段をつけて塗り重ねる
  vec3 dk=uIris[0], lt=uIris[1], md=mix(dk,lt,.42); md=max(mix(vec3(lum(md)),md,1.45),0.); vec3 c=mix(lt*1.06,md,smoothstep(-1.02,-.28,y)); c=mix(c,mix(dk,md,.35),smoothstep(-.42,.10,y)); c=mix(c,dk*.40,smoothstep(.02,.44,y)); float an=atan(g.x,-g.y);
  float ray=sin(an*29.+sin(an*9.)*2.2)*.5+.5, ry=sin(an*17.+1.7)*.5+.5; c*=1.+(ray*.65+ry*.35-.5)*.50*smoothstep(.40,.62,r)*smoothstep(.96,.80,r)*smoothstep(.35,-.35,y);
  float cr=smoothstep(.90,.72,r)*smoothstep(.46,.70,length(g-vec2(0.,.10)))*smoothstep(-.10,-.50,y); c=mix(c,lt*1.18+.06,cr*.70);          // 下にたまる光
  c=mix(c,dk*.34,smoothstep(.74,.90,r)*mix(.62,.95,smoothstep(-.8,.2,y))); c=mix(c,dk*mix(.42,.07,smoothstep(-.95,-.30,y)),smoothstep(.87,.98,r));          // ふち。下は細く明るく
  vec2 gp=(qi+par*.0006)/R; float pr=.46*uGaze.z, pd=length(gp*vec2(1.14,.86)); c=mix(c,dk*.45,smoothstep(pr+.17,pr+.02,pd)*.75); c=mix(c,dk*.035,smoothstep(pr+px+.03,pr-px-.01,pd));
  float sh=smoothstep(.0072,.0052,up); c*=mix(1.,.40,sh)*mix(1.,.72,smoothstep(.0110,.0040,up)); c+=mix(vec3(.10,.13,.20),lt*.30,.5)*smoothstep(.52,.80,r)*smoothstep(.92,.80,r)*smoothstep(.10,.45,y)*.55*(1.-uGaze.w);          // 上まぶたの落とす影と、その中の空の照り返し
  vec2 h=(q-par*.0004)/R*vec2(side,1.); vec2 h1=h-vec2(-.33,.36); h1=mat2(.94,.34,-.34,.94)*h1; float a=smoothstep(px,-px,length(h1/vec2(.84,1.22))-.27), b=smoothstep(px,-px,length((h-vec2(.38,-.44))/vec2(1.,1.25))-.115), e=smoothstep(px,-px,length(h-vec2(-.52,-.10))-.062); gl=max(a,max(b*.85,e*.75))*(1.-uGaze.w);
  c=mix(c,vec3(lum(c))*.75,uGaze.w*.6);
  vec3 w=vec3(.93,.915,.93)*mix(vec3(1.),vec3(.95,.84,.84),smoothstep(.76,1.05,abs(p.x)/uEyeP.z)); w*=mix(vec3(1.),vec3(.66,.615,.735),smoothstep(.0066,.0054,up)); c=mix(w,c,smoothstep(1.+px,1.-px,r));
  float pu=fwidth(up)+1e-5, ls=smoothstep(uEyeP.w+pu,uEyeP.w-pu,up); gl*=1.-ls; return mix(c,uLine*uLine,ls); }          // 上のまつ毛の根もとは、目の玉の上まで厚みをもつ
void main(){
  float dz=dissolve(vO); if(uPass>.5) return; int L=int(vL+.5); vec3 n=normalize(vN); if(!gl_FrontFacing) n=-n; vec3 v=normalize(uCam-vW), V=normalize(vVo); float nv=sat(dot(n,v)); vec3 skin=lin(uPal[5]);
  float sun=outerShadow(vW)*mix(cloudShade(vW),1.,.35); vec3 K=levelAt(vW,sun);
  #ifdef OUTLINE
    vec3 oc=skin*skin*vec3(.42,.20,.20)*K*.55; if(uDiss>0.) oc=mix(vec3(.02,.015,.03),oc,smoothstep(0.,.12,dz)); oc=mix(skin*K*.9,oc,lineC()); oc=mix(oc,uGhost.rgb,uGhost.a); gl_FragColor=vec4(uKeep>.5?applyFog(oc,vW):finish(oc,vW,n,v),1.); return;
  #endif
  // 頭から見た光の向き。横の角度だけを使い、境目の絵と比べる
  vec3 Ls=uHeadI*uSunDir; Ls=normalize(Ls); float ph=acos(clamp(Ls.z/max(length(Ls.xz),1e-3),-1.,1.))/PI; float sd=vO.x>=0.?1.:-1.; float same=Ls.x*sd>=0.?1.:0.; vec3 c; float gl=0.;
  float pen=0.; vec3 Lh=normalize(vec3(Ls.x,.0,Ls.z)+vec3(0.,.42,0.)); vec3 no=normalize(uHeadI*n); float geo=smoothstep(-.02,.06,dot(no,Lh)-(1.-vC.a)*.55);
  if(L==0||L==8||L==9){
    vec2 fuv=vec2((abs(vUv.x)+.002)/.088,(vUv.y+.118)/.192); vec4 T=texture(uFaceT,fuv); float k=L==0?smoothstep(.014,.044,vO.z):0.; if(L==8){ T=vec4(.30,0.,T.b,T.a); }
    float thr=mix(T.a,T.b,smoothstep(-.02,.02,Ls.x*sd)); float w=max(fwidth(thr)*1.2,.012); float lit=mix(geo,smoothstep(ph-w,ph+w,thr),k); lit=mix(lit,1.,smoothstep(.019,.012,abs(vO.x))*smoothstep(-.056,-.050,vO.y)*smoothstep(-.026,-.034,vO.y)*k*.85*smoothstep(.46,.26,ph)); 
    if(uHairS>0.&&k>0.){ vec2 hp=vec2(vO.x,vO.y)+vec2(Ls.x*.9,max(Ls.y,.25)*.55+.10)*.0145; float hs=texture(uHairT,vec2(hp.x/.20+.5,(hp.y+.125)/.20)).r; lit*=1.-smoothstep(.42,.58,hs)*k*uHairS; }
    lit*=1.-smoothstep(.28,.62,1.-vC.a); float red=T.g; vec3 s=skin; if(vUv.y<-.050&&red>.45&&L==0){ float li=(red-.5)*2.; s=mix(s,mix(s*vec3(.98,.66,.64),vec3(.62,.12,.14),uMakeup.w),max(li,.0)*.75+uMakeup.w*.35); } else s=mix(s,s*vec3(1.02,.60,.58),min(red*2.,1.)*uMakeup.x*.60*k);
    if(L==9) s=mix(s,s*vec3(.95,.62,.58),vC.r*.55);
    float gls=0.; if(L==0){          // 顔の描きこみ: ほほ、まぶた、鼻の下、くちびる。広い面を一色で残さない
      vec2 q=vec2(abs(vUv.x),vUv.y); vec2 a=(q-vec2(uEyeC.x+.0085,uEyeC.y-.0235))/vec2(.0205,.0125), b=(q-vec2(0.,-.0300))/vec2(.026,.0075); float ck=exp(-dot(a,a)), nb=exp(-dot(b,b));
      s=mix(s,s*vec3(1.02,.66,.63),sat((ck+nb*.30)*uMouth.w)*k);
      vec2 e=(q-vec2(uEyeC.x+.002,uEyeC.y+uEyeP.y*.92))/vec2(uEyeP.z*1.12,.0068); s=mix(s,s*vec3(.93,.70,.68),exp(-dot(e,e))*uEyeC.z*k);          // まぶたの上
      vec2 u=(q-vec2(0.,-.0490))/vec2(.0088,.0034); s=mix(s,s*vec3(.92,.68,.63),exp(-dot(u,u))*.62*k);          // 鼻の下
      float my=q.y-uMouth.x, w=sat(1.-q.x*q.x/(uMouth.y*uMouth.y*.80)), up=smoothstep(.0036*w+.0006,.0036*w-.0004,my)*smoothstep(-.0006,.0004,my), lw=smoothstep(-.0062*w-.0006,-.0062*w+.0006,my)*smoothstep(.0004,-.0006,my); w=smoothstep(.0,.25,w);
      s=mix(s,s*vec3(.93,.50,.51),(up*1.12+lw*.86)*w*uMouth.z); pen=(up*.42+lw*.26)*w*k; vec2 g=vec2(q.x-.0030,my+.0030)/vec2(.0042,.0010); gls=exp(-dot(g,g))*uMouth.z*.55;          // くちびるの色とつや
      vec2 c2=vec2(q.x/.0125,(my+.0100)/.0028); s=mix(s,s*vec3(.94,.72,.67),exp(-dot(c2,c2))*.50*k); }          // 下くちびるの下
    float ink=max(0.,.5-T.r)*2.*k, hi=max(0.,T.r-.5)*2.*k; if(L==8) ink=.62; else ink*=mix(1.,mix(.18,1.,smoothstep(.05,.7,uLids.x)),smoothstep(uEyeC.y+.003,uEyeC.y+.006,vUv.y)*smoothstep(uEyeC.y+.030,uEyeC.y+.026,vUv.y)*smoothstep(.014,.020,abs(vUv.x)));          // 目をとじたら、二重の線は消えていく

    { float fp=length(vec2(dFdx(vUv.y),dFdy(vUv.y))), mz=smoothstep(.034,.026,abs(vUv.x))*smoothstep(-.040,-.046,vUv.y)*smoothstep(-.084,-.074,vUv.y); ink=min(ink*(1.+smoothstep(.0006,.0022,fp)*mix(.45,1.7,mz)),.92); }          // 離れると、線は画面の一点より細くなって肌の色に負ける。そのぶん濃くして、口と鼻を残す
    pen=max(pen,ink); vec3 sh=skinShade(s); c=mix(sh,s,lit); float bd=lit*(1.-lit)*4.; c=mix(c,s*vec3(1.04,.66,.58),bd*.35); c=mix(c,s*s*vec3(.50,.20,.20),sat(ink)); c=mix(c,vec3(1.),max(hi*.55,gls)*(.4+.6*lit)); 
    if(uMakeup.z>0.){ float px=fwidth(vO.x)+1e-5; float s1=smoothstep(.0012+px,.0003,abs(vO.x-.046-(vO.y+.01)*.22+.0012*sin(vO.y*420.)))*smoothstep(-.052,-.046,vO.y)*smoothstep(.040,.034,vO.y)*step(.02,vO.z); c=mix(c,skin*vec3(.70,.40,.38),s1*uMakeup.z*.85); }
    if(uTear>.01&&k>0.){ vec2 t=vec2(abs(vO.x),vO.y)-vec2(.0385,-.0265); float ty=-t.y, px=fwidth(ty)+1e-5, TT=fract(uTime*.15+sd*.21+.3), len=.052*smoothstep(0.,.62,TT), wob=.0010*sin(ty*170.+sd*2.), wd=.00125+.00035*sin(ty*130.+1.); float sr=smoothstep(wd+px,wd-px*.4,abs(t.x-wob))*step(-.002,ty)*smoothstep(len+.002,len-.003,ty), bd2=smoothstep(.0025+px,.0025-px,length(vec2(t.x-wob,(ty-len)*.78))); float a=max(sr*.62,bd2)*smoothstep(1.,.80,TT)*uTear; c=mix(c,mix(c*1.10+.10,vec3(.96,.985,1.),.6),a); gl=max(gl,bd2*.5*uTear); }
    // 丸みと奥まり: 横や下を向いた面、目頭のくぼみ、鼻すじの光と反対の側を、やわらかく赤みのある色でしずめる
    vec2 e1=(vec2(abs(vO.x),vO.y)-vec2(.0140,.0005))/vec2(.0062,.0120); float so=exp(-dot(e1,e1))*k, ns=smoothstep(.12,.50,-no.x*sign(Ls.x))*smoothstep(.0155,.0090,abs(vO.x))*smoothstep(-.0500,-.0440,vO.y)*smoothstep(.016,-.012,vO.y)*k;
    float md=sat(smoothstep(.97,.40,no.z)*mix(.62,.80,uEyeC.w)+smoothstep(-.12,-.70,no.y)*.45+so*.42+ns*.60)*(L==0?1.:.5); c*=mix(vec3(1.),vec3(.955,.785,.755),md);
    float rim=smoothstep(.60,.95,1.-nv)*smoothstep(-.2,.5,dot(n,celDir())); c+=s*rim*.12*(L==9?.8:1.);
  } else if(L==1){ float up=(vC.r*.04-.02)*uLids.x+uLids.z*(1.-uLids.x)-vUv.y; c=iris(vUv,sd,up,V,gl); if(uTear>.01){ float lo=vUv.y-(vC.g*.04-.02); float po=smoothstep(.0055,.0012,lo); c=mix(c,vec3(.95,.97,1.),po*.55*uTear); gl=max(gl,po*.25*uTear); } c*=mix(.86,1.,smoothstep(.2,.8,geo)); }
  else if(L==2){ float a=vUv.x*10.; c=mix(uLine*uLine,mix(uLine,uPal[4]*uPal[4],.55)*vec3(1.05,.75,.75),smoothstep(.72,1.12,a)*.75); }
  else if(L==3) c=uBrowC*uBrowC; else if(L==4) c=vUv.x>.05?uLine*uLine*1.3:skin*vec3(.92,.62,.60); else if(L==5) c=mix(vec3(.30,.055,.06),vec3(.46,.12,.12),smoothstep(.02,.09,vUv.x)); else if(L==6) c=vec3(.88,.86,.86); else c=vec3(.72,.24,.24);
  if(L==1) pen=sat(1.12-1.35*lum(c)); else if(L==2||L==3) pen=1.;          // 紙になった時に残す墨。ひとみの濃淡を残さないと、にらんだ目になる
  if(uStone>.5) c=skin*(lum(c)/max(lum(skin),.001));          // 石像: 血の色を消し、彫った石の一色にする
  c*=K; c+=pointLights(vW,n,.35)*(L==0||L==9?skin:c/max(K,vec3(.05)))*.8; if(uFill.w>.001) c+=c/max(K,vec3(.08))*uFillC*uFill.w*(uAmbSky*.55+uAmbGnd*.4+.03)*smoothstep(-.35,.85,dot(normalize(vec3(n.x,n.y*.4,n.z)),uFill.xyz)); c=mix(c,vec3(1.25)*(K*.5+.35),gl); c=endColor(c,n,v,vW,dz,nv);
  if(uKeep<.5&&(L<4||L==8)){ float b=blankAmt(vW); if(b>.002) c=mix(c,mix(vec3(.86,.82,.73),vec3(.075,.062,.095),pen*.86*(1.-gl)),smoothstep(.18,.8,b)*(L==1?1.:sat(pen*1.6))); }
  gl_FragColor=vec4(c,1.);
}`;

// ---- 体・服・髪 ----
const BODY_V = /* glsl */`
#include <common>
#include <skinning_pars_vertex>
attribute vec4 aCol,aMat,aOut,aTan; attribute vec2 aUvB; varying vec3 vW,vN,vO,vR,vT; varying vec2 vUv,vUvB; varying vec4 vC; flat varying vec4 vM,vX; uniform float uOut; uniform vec4 uLeg[3],uArm[2];
${OUTV}
#ifdef USE_SKINNING
// 上げた脚が服を突きぬけないよう、すそと外套の点を脚の外へ出す。押す向きは、仕立てた時にその点が脚のどちら側にあったかで決める。重ね着の順は変えない
// o: 仕立てた時の点(腰に下がる固い物は、その下の端) p: 動いた後のその点 n: 面の向き
void legOut(inout vec3 p,inout vec3 n,vec3 o,float f,vec4 A,vec4 B,mat4 M,vec2 z,float w){
  vec3 ab=B.xyz-A.xyz; float q=dot(o-A.xyz,ab)/dot(ab,ab), t=clamp(q,0.,1.); w*=smoothstep(1.4,1.,q)*smoothstep(z.x,z.y,q); if(w<.01) return; vec3 D=o-(A.xyz+ab*t); float D0=length(D), r=mix(A.w,B.w,t); r=D0<r?D0*.995:r*.995+.035*(1.-exp((r-D0)/.035));
  vec3 u=normalize(mat3(M)*D), a=(M*vec4(A.xyz,1.)).xyz, e=(M*vec4(B.xyz,1.)).xyz-a, d=p-a; d-=e*clamp(dot(d,e)/dot(e,e),0.,1.); float k=dot(d,u), l=length(d-u*k), h=sqrt(max(r*r-l*l,0.))-k; if(h<=0.) return;
  vec3 g=u*min(h,.30)*w*(1.-smoothstep(r,r*2.,l)); n=mix(n,mat3(M)*normal.xyz,f*min(length(g)/max(length((M*vec4(o,1.)).xyz-p),1e-4),1.)); p+=g;
}
// 脚のつけ根のあたりの布は、帯の下の線を軸に、太ももと同じ向きへ回す(上の 10cm ほど。その下は、ずれた分だけ平行に動く)。押しだすだけだと、布が上へ折り重なって裂けて見える。H: 腰の向き
void legRide(inout vec3 p,vec3 o,vec4 A,vec4 B,mat3 M,mat3 H,float w){
  vec3 ab=B.xyz-A.xyz; float L=length(ab), s=max(A.y+.11*L-o.y,0.), k=.24*L; w*=smoothstep(2.1,1.,abs(o.x-A.x)/A.w); if(w<.01||s<=0.) return;
  vec3 u=normalize(M*(o-(A.xyz+ab*clamp(dot(o-A.xyz,ab)/(L*L),0.,1.)))), g=(H-M)*vec3(0.,k*(1.-exp(-s/k)),0.); p+=g*w*smoothstep(0.,.02,dot(g,u));
}
#endif
void main(){
  float ly=aTan.z<-.1&&aTan.w>-.25&&aMat.x<.019?(aTan.z<-.65?uPass<.5?aTan.z*5.+3.5:0.:-aTan.z*4.):0.;          // 重ね着の何枚下か。裏地(-.7 から)は中から見るので、逆に少し手前へ
  #ifdef OUTLINE
    if((aTan.z<-.65&&aTan.w>-.25&&aMat.x<.019)||dot(aOut.xyz,aOut.xyz)<.1){ gl_Position=vec4(0.,0.,2.,1.); return; }          // 裏地と毛皮(向きがゼロ)に輪郭線はいらない。面ごと画面の外へ逃がすので、線を描く点と一枚の面にしないこと(lods.py が分けている)
  #endif
  vec3 objectNormal=normalize(normal.xyz);
  #include <skinbase_vertex>
  mat4 sm=mat4(0.); sm+=skinWeight.x*boneMatX; sm+=skinWeight.y*boneMatY; sm+=skinWeight.z*boneMatZ; sm+=skinWeight.w*boneMatW; sm=bindMatrixInverse*sm*bindMatrix; mat3 nm=mat3(modelMatrix)*mat3(sm);
  vec3 sp=(sm*vec4(position,1.)).xyz, sn=mat3(sm)*objectNormal;
  float cw=uLeg[0].w>0.?dot(skinWeight,step(vec4(22.5),skinIndex)*step(skinIndex,vec4(39.5))):0.;
  if(cw>.002||(uLeg[0].w>0.&&aTan.w<-.25&&skinIndex.x>22.5&&skinIndex.x<39.5)){
    cw=smoothstep(0.,.008,cw); vec4 mx=vec4(-1.,1.,1.,1.); vec3 o=position; float f=1.; if(aTan.w<-.25){ o+=aTan.xyz*.254; f=(-aTan.w-.3)*2.; cw=1.; }          // 固い物は、つけ根(f=0)で開くように、下の端が押された分だけ動く
    vec3 p0=(sm*vec4(o,1.)).xyz, p=p0; mat4 m1=bindMatrixInverse*getBoneMatrix(15.),m2=bindMatrixInverse*getBoneMatrix(16.),m3=bindMatrixInverse*getBoneMatrix(19.),m4=bindMatrixInverse*getBoneMatrix(20.);
    mat4 m0=bindMatrixInverse*getBoneMatrix(0.); legRide(p,o,uLeg[0],uLeg[1],mat3(m1),mat3(m0),cw); legRide(p,o,uLeg[0]*mx,uLeg[1]*mx,mat3(m3),mat3(m0),cw);
    vec2 zs=vec2(-.4,-.05), zt=vec2(-.11,.06); legOut(p,sn,o,f,uLeg[1],uLeg[2],m2,zs,cw); legOut(p,sn,o,f,uLeg[1]*mx,uLeg[2]*mx,m4,zs,cw); legOut(p,sn,o,f,uLeg[0],uLeg[1],m1,zt,cw); legOut(p,sn,o,f,uLeg[0]*mx,uLeg[1]*mx,m3,zt,cw); sp+=(p-p0)*f;
  }
  if(aTan.z>.75&&aTan.w>-.25&&aMat.x<.019){          // 肩掛け: 仕立てた時の上腕からの近さを保つ。腕を回して袖がめりこんだ分だけ、今の腕から見て外へ押す
    float k=position.x<0.?-1.:1.; vec4 A=uArm[0], B=uArm[1]; A.x*=k; B.x*=k; mat4 M=bindMatrixInverse*getBoneMatrix(k<0.?11.:6.); vec3 ab=B.xyz-A.xyz, d=position-A.xyz; float q=dot(d,ab)/dot(ab,ab), D0=min(length(d-ab*clamp(q,0.,1.)),A.w);
    vec3 a=(M*vec4(A.xyz,1.)).xyz, e=(M*vec4(B.xyz,1.)).xyz-a, g=sp-a; float t=dot(g,e)/dot(e,e); g-=e*clamp(t,0.,1.); float l=max(length(g),1e-4); sp+=g/l*max(D0-l,0.)*smoothstep(-.02,.30,q)*smoothstep(1.5,1.1,q);
  }
  vec4 wp=modelMatrix*vec4(sp,1.); vN=normalize(mat3(modelMatrix)*sn); vO=position; vR=objectNormal; vUv=uv*4.; vUvB=aUvB; vC=aCol; vM=aMat; vX=aTan; vT=nm*(aTan.xyz+vec3(1e-5));
  #ifdef OUTLINE
    wp.xyz=lineOut(wp.xyz,normalize(nm*aOut.xyz),aOut.w); wp.xyz+=normalize(wp.xyz-uCam)*.003*smoothstep(.45,.0,aOut.w);
  #endif
  if(aTan.z>.2&&aTan.z<.75&&aTan.w>-.25&&aMat.x<.019){ vec3 e=normalize(uCam-wp.xyz); wp.xyz+=e*aTan.z*.010*cw*smoothstep(0.,.25,dot(vN,e)); }          // 揺れる布の縁飾りは、下の布にうもれないよう少し手前へ
  vW=wp.xyz; if(uLeg[0].w>0.) wp.xyz+=(uPass<.5?normalize(wp.xyz-uCam):uSunDir*-2.)*ly*.010*cw;          // 重ね着の下の布は、1枚ごとに 1cm 奥へ
  if(uLeg[0].w>0.) wp.xyz+=(uPass<.5?normalize(wp.xyz-uCam):uSunDir*-2.)*mix(.024,.040,smoothstep(-.30,-.10,position.y-uLeg[0].y))*dot(skinWeight,step(vec4(14.5),skinIndex)*step(skinIndex,vec4(16.5))+step(vec4(18.5),skinIndex)*step(skinIndex,vec4(20.5)));          // 脚は奥行きだけ少し下げ、布をいつも手前にする(脚を上げるとふくらむ、つけ根ほど大きく)。影の描画では光の反対側へ下げる(布に、脚の影のしみが出ないように)
  gl_Position=projectionMatrix*viewMatrix*wp;
}`;
const BODY_F = /* glsl */`
varying vec3 vW,vN,vO,vR,vT; varying vec2 vUv,vUvB; varying vec4 vC; flat varying vec4 vM,vX; uniform sampler2D uFoldT; uniform vec4 uFoldP; uniform vec3 uPal[9]; uniform float uToon, uScale, uCollar; uniform vec4 uHeadC; uniform mat3 uHeadI; uniform vec4 uHairX; uniform vec3 uHairTip; uniform float uStone;
${CEL}
vec3 bumpN(vec3 p, vec3 n, float h, float k){ vec3 dx=dFdx(p),dy=dFdy(p); float hx=dFdx(h),hy=dFdy(h); vec3 r1=cross(dy,n),r2=cross(n,dx); float det=dot(dx,r1); vec3 g=sign(det)*(hx*r1+hy*r2); return normalize(abs(det)*n-g*k); }
// しわの絵(高さ)から、面の向きをかたむける。cav: 谷の深さ。uFoldP: 絵の幅, 高さ, 高さの幅(m), 強さ
vec3 foldN(vec3 p, vec3 n, out float cav){ cav=0.; if(uFoldP.z<=0.||vUvB.x+vUvB.y<.006) return n; vec4 e=vec4(1.478,.612,-.612,-1.478); vec2 q=1./uFoldP.xy;
  // 絵の高さは256段しかないので、となりとの差だけだと影のふちが階段になる。まわり8点(半径1.6画素)の傾きをならして使う
  #define FT(x,y) texture(uFoldT,vUvB+vec2(x,y)*q).r
  float h0=FT(0.,0.), s0=FT(e.x,e.y), s1=FT(e.y,e.x), s2=FT(e.z,e.x), s3=FT(e.w,e.y), s4=FT(e.w,e.z), s5=FT(e.z,e.w), s6=FT(e.y,e.w), s7=FT(e.x,e.z);
  vec2 g=vec2((s0+s7-s3-s4)*.924+(s1+s6-s2-s5)*.383,(s1+s2-s5-s6)*.924+(s0+s3-s4-s7)*.383)/6.4*uFoldP.z*uFoldP.w, ux=dFdx(vUvB)*uFoldP.xy, uy=dFdy(vUvB)*uFoldP.xy; cav=((s0+s1+s2+s3+s4+s5+s6+s7)*.125-h0)*.62*uFoldP.z; vec3 dx=dFdx(p),dy=dFdy(p),r1=cross(dy,n),r2=cross(n,dx); float det=dot(dx,r1); return normalize(abs(det)*n-sign(det)*(dot(g,ux)*r1+dot(g,uy)*r2)); }
// 縁かざりの文様。s: 縁にそった長さ, d: 縁からの距離(m)。返り値: 覆い
float bandAA(float x, float w, float px){ return smoothstep(w+px,w-px,abs(x)); }
float motif(int id, vec2 q){ float px=max(fwidth(q.x)+fwidth(q.y),1e-5)*.7; float s=q.x,d=q.y,m=0.;
  if(id==1){ m=bandAA(d-.0045,.00055,px)*smoothstep(.62+px*90.,.55,abs(fract(s/.0075)-.5)*2.); }                                   // 縫い目
  else if(id==2){ m=max(bandAA(d-.0060,.0013,px),bandAA(d-.0105,.0006,px)); }                                                          // 二本線
  else if(id==3){ float f=abs(fract(s/.022)-.5)*2.; m=max(bandAA(d-.006-f*.011,.0011,px),max(bandAA(d-.0030,.0008,px),bandAA(d-.0205,.0008,px))); }   // 山形
  else if(id==4){ vec2 c=vec2((fract(s/.026)-.5)*.026,d-.0135); float r=abs(c.x)*.9+abs(c.y); m=max(max(bandAA(r-.0072,.0009,px),smoothstep(.0028+px,.0028-px,r)),max(bandAA(d-.0035,.0009,px),bandAA(d-.0235,.0009,px))); }   // ひし形
  else if(id==5){ float P=.046, x=(fract(s/P)-.5)*P, sg=mod(floor(s/P),2.)*2.-1.; vec2 c=vec2(x,(d-.017)*sg); float a=atan(c.y+.002,c.x), r=length(c+vec2(0.,.002)); float sp=bandAA(r-.0022-.0010*(a+PI),.0010,px)*step(r,.0092); m=max(max(sp,bandAA(c.y-.0085+x*x*18.,.0009,px)),max(bandAA(d-.0040,.0010,px),bandAA(d-.0300,.0010,px))); }   // 渦
  else if(id==6){ float P=.034, k=s/P; float st=.0045*sin(k*PI*2.); float y=d-.0150-st; m=bandAA(y,.0008,px); for(int i=0;i<2;i++){ float e=float(i)*.5; float kk=fract(k+e)-.5; vec2 c=vec2(kk*P,d-.0150-(i==0?.0068:-.0068)); float an=i==0?.55:-.55; c=vec2(c.x*cos(an)+c.y*sin(an),-c.x*sin(an)+c.y*cos(an)); float lf=length(c/vec2(.0078,.0032)); m=max(m,smoothstep(1.+px*180.,1.-px*180.,lf)); } m=max(m,max(bandAA(d-.0030,.0009,px),bandAA(d-.0270,.0009,px))); }   // 葉のつる
  else if(id==7){ float P=.020, k=floor(s/P), x=(fract(s/P)-.5)*P, y=d-.0140; float h=fract(sin(k*12.9898)*43758.5453), h2=fract(sin(k*78.233)*12345.678); m=bandAA(x+(h-.5)*.004,.0009,px)*step(abs(y),.0072); m=max(m,bandAA(y-(h-.5)*.010-x*(h2>.5?1.:-1.),.0009,px)*step(abs(x),.0052)); if(h2>.35) m=max(m,bandAA(y+(h2-.5)*.009+x*.7,.0008,px)*step(abs(x),.0045)); m=max(m,max(bandAA(d-.0030,.0009,px),bandAA(d-.0250,.0009,px))); }   // 古い文字
  else if(id==8){ vec2 c=vec2((fract(s/.030)-.5)*.030,d-.0130); float a=atan(c.x,c.y), r=length(c), f=mix(.0026,.0085,pow(abs(cos(a*2.)),7.)); m=max(smoothstep(px,-px,r-f),max(bandAA(d-.0025,.0008,px),bandAA(d-.0235,.0008,px))); vec2 e=vec2((fract(s/.030+.5)-.5)*.030,d-.0130); m=max(m,smoothstep(.0017+px,.0017-px,length(e))); }   // 星
  return m; }
// 布いちめんの柄。q は布の上の位置(m)
vec3 starAt(vec2 c){ float h=fract(sin(dot(c,vec2(12.9898,78.233)))*43758.5453); return vec3(.18+.64*fract(h*57.31+.17),.18+.64*fract(h*91.7+.37),h); }
float weave(int id, vec2 q){ float px=max(fwidth(q.x)+fwidth(q.y),1e-5)*.7, m=0.;
  if(id==20){ vec2 g=abs(fract(q/.060)-.5)*.060; m=max(bandAA(g.x-.012,.0055,px),bandAA(g.y-.012,.0055,px))*.5+.5*bandAA(g.x-.012,.0055,px)*bandAA(g.y-.012,.0055,px); m=max(m,max(bandAA(g.x-.026,.0008,px),bandAA(g.y-.026,.0008,px))*.8); }   // 格子
  else if(id==21) m=bandAA((fract(q.x/.028)-.5)*.028,.0042,px);                                                                                        // 縦じま
  else if(id==22){ vec2 r=vec2(q.x+q.y,q.x-q.y)*.7071; vec2 g=abs(fract(r/.040)-.5)*.040; m=max(bandAA(g.x-.020,.0007,px),bandAA(g.y-.020,.0007,px)); }   // 刺し子
  else if(id==23){ vec2 P=vec2(.072,.092); vec2 k=q/P; k.x+=mod(floor(k.y),2.)*.5; vec2 c=(fract(k)-.5)*P; float a=atan(c.x,c.y), r=length(c); float f=.0150+.0065*cos(a*4.); m=bandAA(r-f,.0010,px); m=max(m,smoothstep(px,-px,r-.0050-.0030*cos(a*8.))); m=max(m,bandAA(length(c-vec2(0.,.030*sign(c.y)))-.0055,.0010,px)); }   // 花紋
  else if(id==24){ vec2 P=vec2(.050,.050); vec2 k=q/P; k.x+=mod(floor(k.y),2.)*.5; vec2 c=(fract(k)-.5)*P; m=smoothstep(.0040+px,.0040-px,length(c)); }   // 水玉
  else if(id==25){ vec2 c=vec2((fract(q.x/.0085)-.5)*2.,fract(q.y/.0075)); m=smoothstep(.20,.75,abs(abs(c.x)-.5+abs(c.y-.5)*.55)); }                    // 編み目
  else if(id==26){ vec2 P=vec2(.086,.074), k=floor(q/P); for(int j=-1;j<=1;j++) for(int i=-1;i<=1;i++){ vec2 c=k+vec2(i,j); vec3 h=starAt(c), g=starAt(c+vec2(1.,0.)); vec2 a=(c+h.xy)*P, b=(c+vec2(1.,0.)+g.xy)*P, e=abs(q-a); float R=mix(.0036,.0105,h.z*h.z);
    m=max(m,smoothstep(1.+px*1.6/R,1.-px*1.6/R,sqrt(e.x/R)+sqrt(e.y/R))); m=max(m,smoothstep(R*.24+px,R*.24-px,length(e))); if(h.z>.42){ vec2 d=b-a, w=q-a; float t=clamp(dot(w,d)/dot(d,d),.14,.86); m=max(m,smoothstep(.00055+px,.00055-px,length(w-d*t))*.62); } } }   // 星図: 大小の星と、つなぐ線
  else if(id==27){ float r=floor(q.y/.0235), h=fract(sin(r*12.9898)*43758.5453), y=q.y-(r+.36)*.0235+.0011*sin(q.x*31.+r*2.3), w=q.x/.074+h*7., wi=floor(w); float ln=mix(.55,.92,fract(sin(wi*3.7+r*17.3)*24634.6345)); float u=(q.x-y*.50)/.0064, k=floor(u), t=(u-k)*6.2832, a=fract(sin(k*78.233+r*37.7)*43758.5453);
    float H=a<.20?.0078:a<.33?-.0056:mix(.0030,.0042,fract(a*7.)), f=H*(.5-.5*cos(t)), df=H*.5*sin(t)*6.2832/.0064, d=abs(y-f)/sqrt(1.+df*df), e=t>3.1416?.00082:.00044; m=smoothstep(e+px,max(e-px,0.),d)*min(1.,e*1.5/px); if(a>.58&&a<.72) m=max(m,smoothstep(.0009+px,max(.0009-px,0.),length(vec2((t/6.2832-.5)*.0064,y-.0070)))*min(1.,.0014/px)); m*=smoothstep(ln+.02,ln-.02,w-wi); }   // 手書きの文字: 一字ずつ背の高さを変えた、ひと続きの波。言葉のあいだはあける
  return m; }
vec3 shadeOf(vec3 b, vec3 t){ float l=lum(b); vec3 s=mix(vec3(l),b,1.22); return max(s,0.)*t; }
void main(){
  if(uCollar>0.&&int(vM.x*255.+.5)==15&&vO.y<uCollar&&vO.z>-.03&&abs(vO.x)>.72*vO.z) discard;          // 高い立ちえりの内側に入った髪は描かない(先がえりを突き抜けるので)
  float dz=dissolve(vO); if(uPass>.5) return; int layer=int(vM.x*255.+.5), slot=int(vM.w*255.+.5), pat=int(vX.w*127.+.5);  float em=vM.y, gloss=vM.z; if(uStone>.5&&layer==3){ layer=10; gloss=0.; } vec3 n=normalize(vN); if(!gl_FrontFacing&&layer!=15) n=-n; vec3 v=normalize(uCam-vW); float dist=length(uCam-vW), nv=min(abs(dot(n,v)),1.);          // 髪の房は、遠目の形では表と裏が重なった板になる。裏が勝っても暗くならないよう、向きは返さない
  vec3 base=lin(vC.rgb); if(slot>0&&slot<9) base=lin(uPal[slot])*(vC.rgb*2.)*(vC.rgb*2.*.5+.5);
  float sun=outerShadow(vW)*mix(cloudShade(vW),1.,.35); vec3 K=levelAt(vW,sun), Lc=celDir();
  #ifdef OUTLINE
    vec3 oc=mix(vec3(lum(base)),base,1.3)*(layer==5||slot==5?vec3(.36,.16,.15):vec3(.20,.17,.22))+vec3(.010,.007,.016); oc=mix(base*K*.9,oc*(K*.62+.04),lineC()); if(uDiss>0.) oc=mix(vec3(.02,.015,.03),oc,smoothstep(0.,.12,dz)); oc=mix(oc,uGhost.rgb,uGhost.a); gl_FragColor=vec4(uKeep>.5?applyFog(oc,vW):finish(oc,vW,n,v),1.); return;
  #endif
  float ao=vC.a, near=smoothstep(9.,2.5,dist); vec3 c, tint=vec3(.60,.56,.72); float ndl, lit;
  if(layer==15){ // 髪
    float u=vUv.x, t=vUv.y, id=fract(vX.w*7.31+.5); vec3 T=normalize(vT); float px=fwidth(u)*1.5;
    float ln=texture(uNoise,vec2(u*.9+id*3.7,t*.035+id)).r*.55+texture(uNoise,vec2(u*2.6+id*1.9,t*.05+id*2.)).g*.45; float fine=smoothstep(.9,.15,px);
    base=mix(base,uHairTip*uHairTip,smoothstep(.45,1.,t)*uHairX.x); vec3 b2=mix(base*base*.6+base*.28,base,smoothstep(.0,.42,t)*.55+.45); b2*=1.+(ln-.5)*.42*fine*mix(.6,1.,t); base=b2;
    ndl=dot(n,Lc); float s=ndl*.5+.5+(ao-.92)*.95+(ln-.5)*.20*fine; lit=smoothstep(.47,.52,s); float deep=smoothstep(.16,.30,s); tint=vec3(.56,.50,.66); vec3 sh=shadeOf(base,tint); c=mix(mix(sh*.66,sh,deep),base,lit);
    // 天使の輪: 房の向きに直交する帯。毛の一本ずつの長さで上下のふちをほどく。色は、髪の色をそのまま明るくした物
    vec3 hh=normalize(v+normalize(Lc+vec3(0.,.55,0.))*.72); float st=mix(.5,texture(uNoise,vec2(u*5.3+id*5.1,t*.03+id*3.)).r*.6+ln*.4,fine); float th=dot(T,hh)+(id-.5)*.10+uHairX.y-.02; float w=.085+.10*uHairX.z;
    float body_=smoothstep(.10,.25,t)*smoothstep(.98,.70,t)*smoothstep(-.10,.30,dot(n,hh)-.45)*smoothstep(.62,.86,ao+.08)*smoothstep(.25,.4,gloss); float pr=1.-abs(th)/w; float ring=smoothstep(st*.95-.10,st*.95+.16,pr)*body_, soft_=smoothstep(-1.1,.6,pr)*body_;
    vec3 hc=mix(base*1.9+base*base*1.4+.02,vec3(1.,.975,.95),.10+.42*lum(base)); c+=base*soft_*.16*mix(.4,1.,lit)*uHairX.w; c=mix(c,hc,ring*mix(.26,.74,lit)*uHairX.w); float r2=smoothstep(.045,.015,abs(th+.19+(st-.5)*.10))*body_*fine; c+=base*r2*.32*lit*uHairX.w;
    float rim=smoothstep(.62,.80,1.-nv)*smoothstep(-.25,.35,dot(n,Lc)); c+=(base*.9+.05)*rim*.55*ao; c*=K;
  } else {
    float k=near, cav; vec2 q=vUv; vec3 ng=n; n=mix(n,foldN(vW,n,cav),smoothstep(22.,7.,dist)); float fl=dot(n,Lc)-dot(ng,Lc), fu=n.y-ng.y; cav*=near; base*=1.-clamp(cav*650.,-.10,.42);
    // 布の文様
    if(pat>0){ vec3 pc=lin(uPal[int(vX.x*127.+.5)]); float m=pat<20?motif(pat,q):weave(pat,q); m*=smoothstep(14.,5.,dist); if(pat==1){ base*=1.-m*.45*near; } else if(pat==25){ base*=mix(1.,.72+.42*m,near); n=bumpN(vW,n,m,.0016*near); } else if(pat==22){ base*=1.-m*.35; } else base=mix(base,pat<20?pc:mix(base,pc,vX.y),m); }
    vec3 nf=n; if(layer>0&&layer<15&&layer!=5){ float sc=(layer==1?2.6:layer==3?1.4:layer==11?1.6:layer==10?1.8:1.8)*uScale; vec4 s=surfTri(vO,vR,float(layer),sc); base*=mix(1.,s.b*2.12,(layer==10||layer==4?.95:layer==1?.42:.62)*max(k,.25)); n=normalize(mix(n,bumpN(vW,n,s.b,(layer==1?.0022:layer==10?.05:layer==11?.03:.010)*k),layer==3?.0:1.)); }
    ndl=dot(ng,Lc); float s=ndl*.5+.5+(mix(dot(nf,Lc),dot(n,Lc),layer==1?.10:layer==2||layer==10?.3:1.)-ndl)*uToon+(ao-.94)*.85-max(cav,0.)*160.;       // 布目の細かな凹凸は、影のさかいに出さない(れんがのように見えてしまう)。重なりの陰(ao)で暗くなる所は、さかいをやわらかくする(面の形が角ばって出る)
    float w=(slot==5?.035:layer==11?.09:.022)+(1.-ao)*(slot==5?.12:.75); lit=smoothstep(.485-w,.485+w,s); float deep=smoothstep(.17,.30,s);
    if(slot==5&&uHeadC.w>0.){ vec3 hd=(vO-uHeadC.xyz)/uHeadC.w; float yb=-.143+.046*smoothstep(.006,.060,abs(hd.x)); lit*=1.-smoothstep(yb-.0030,yb+.0030,hd.y)*smoothstep(.080,.070,abs(hd.x)); }          // あごが首に落とす影
    if(slot==5){ vec3 sh=base*mix(vec3(.80,.54,.54),vec3(.92,.715,.725),smoothstep(.10,.75,lum(base))); c=mix(sh*mix(.80,1.,deep),base,lit); c=mix(c,base*vec3(1.04,.66,.58),lit*(1.-lit)*4.*.35);
      if(uHeadC.w>0.&&vO.z>0.){ float h=(uHeadC.y-.098)/1.505, u=abs(vO.x)/(.125+.33*(h-1.)), y=vO.y/h, d=y-1.3930-.0165*smoothstep(.05,1.,u), f=smoothstep(.09,.24,u)*smoothstep(1.02,.50,u)*smoothstep(0.,.035,vO.z); float lo=exp(-pow((d+.0036)/.0040,2.))*f, up=exp(-pow((d-.0032)/.0034,2.))*f, pit=exp(-pow(vO.x/.0100,2.)-pow((y-1.3955)/.0085,2.)); c=mix(c,sh*vec3(1.,.97,.96),clamp(lo*.60+pit*.42,0.,.7)*lit); c+=base*up*.055*lit; } }          // 鎖骨: 骨の下にやわらかい陰、上にうすい光、のどもとのくぼみ
    else if(layer==3){ // 金属: くっきりした映りこみ
      vec3 r=reflect(-v,n); float e=r.y*.5+.5; vec3 rr=normalize(uHeadI*r); float b1=smoothstep(.50,.56,e)*.55+smoothstep(.70,.74,e)*.45, b2=smoothstep(.16,.10,abs(e-.36))*.35; vec3 dk=shadeOf(base,vec3(.34,.33,.44)); vec3 md=base*.74; vec3 hi=mix(base*1.35+.10,vec3(1.),.30); c=mix(dk,md,smoothstep(.22,.30,s)); c=mix(c,hi,b1*mix(.40,.95,lit)*mix(.55,1.,ao)); c+=base*b2*.55; float sp=smoothstep(.955,.972,dot(n,normalize(v+Lc)));
      if(uHeadC.y>1.4&&uHeadC.y<1.82&&vO.z>0.){ float h=(uHeadC.y-.098)/1.505, y=vO.y/h, cm=smoothstep(.175,.150,abs(vO.x)/h)*smoothstep(1.06,1.10,y)*smoothstep(1.42,1.40,y), t=vO.x/h*.55+y, px=fwidth(t)+1e-5, xh=vO.x/h, tp=sqrt(max(0.,1.-(xh+.078)*(xh+.078)/.0036)); sp*=1.-cm; float g=smoothstep(.0125*tp+px,.0125*tp-px,abs(t-1.300))+smoothstep(.0036*tp+px,.0036*tp-px,abs(t-1.274)); c=mix(c,vec3(1.10),min(g,1.)*step(.05,tp)*cm*.60*gloss*mix(.25,1.,lit)); }          // 胸当て: 丸い光が左右に並ぶと胸のふくらみに見えるので、ななめの短い一すじを片側にだけ置く
      c=mix(c,vec3(1.25),sp*.85*gloss); }
    else { vec3 sh=shadeOf(base,mix(tint,vec3(.70,.60,.64),.35)); c=mix(sh*mix(.70,1.,deep),base*mix(.94,1.04,smoothstep(.55,.95,s)),lit); c*=1.+clamp(fu,-.6,.6)*.26; c=mix(c,base*vec3(1.02,.80,.80),lit*(1.-lit)*4.*.22); if(gloss>.25){ float sp=smoothstep(.90,.97,dot(n,normalize(v+Lc))); c+=(base*.8+.10)*sp*gloss*.55*lit; } }
    float rim=smoothstep(.58,.82,1.-nv)*smoothstep(-.25,.40,dot(n,Lc)); c+=(base*.75+.045)*rim*.50*mix(.4,1.,ao)*(slot==5?.6:1.); if(uStone>.5&&slot==5) c=base*(lum(c)/max(lum(base),.001)); c*=K; c+=base*em*3.2;
  }
  c+=base*pointLights(vW,n,.35)*mix(.6,1.,ao)*.8; if(uFill.w>.001) c+=base*uFillC*uFill.w*(uAmbSky*.55+uAmbGnd*.4+.03)*smoothstep(-.35,.85,dot(n,uFill.xyz))*mix(.6,1.,ao);
  gl_FragColor=vec4(endColor(c,n,v,vW,dz,nv),1.);
}`;

const V3 = (x = 0, y = 0, z = 0) => new THREE.Vector3(x, y, z), V4 = (x = 0, y = 0, z = 0, w = 0) => new THREE.Vector4(x, y, z, w);
export const SLOT = ['', 'main', 'sub', 'trim', 'hair', 'skin', 'leather', 'metal', 'glow'];
const DEF = { main: '#8a8f9c', sub: '#5a5f6e', trim: '#d9b36a', hair: '#5a4334', skin: '#ffe0cf', leather: '#6b4a32', metal: '#c4c9d4', glow: '#8fe8ff' };
let blankT = null; const blank = () => { if (!blankT) { blankT = new THREE.DataTexture(new Uint8Array([0, 0, 0, 255]), 1, 1); blankT.needsUpdate = true; } return blankT; };

export class CharaLook {
  constructor(pal = {}, o = {}) {
    const p = { ...DEF, ...pal }, v = x => ({ value: x }); this.o = o;
    this.u = { uPal: v(SLOT.map(k => k ? hex(p[k]) : V3(1, 1, 1))), uFlash: v(V4()), uDiss: v(0), uKeep: v(0), uAlpha: v(1), uGhost: v(V4()), uBase: v(V4(0, 0, 0, 1.7)), uToon: v(1), uScale: v(1), uCollar: v(0), uFoldT: v(blank()), uFoldP: v(V4(1, 1, 0, 1)), uOut: v(o.outline ?? .0021), uLeg: v([V4(), V4(), V4()]), uArm: v([V4(), V4()]), uHeadC: v(V4()), uHeadI: v(new THREE.Matrix3()), uStone: v(0), uHairX: v(V4(0, 0, .3, 1)), uHairTip: v(hex(p.hair)),
      uFaceT: v(blank()), uHairT: v(blank()), uHairS: v(0), uIris: v([hex('#2f4a7c'), hex('#7fb4e6')]), uLine: v(hex('#2a1a20')), uBrowC: v(hex(p.hair).multiplyScalar(.66)), uGaze: v(V4(0, 0, 1, 0)), uMakeup: v(V4(.4, 0, 0, 0)), uEyeP: v(V4(.0136, .0166, .0222, 0)), uTear: v(0), uMouth: v(V4(-.0605, .016, 0, 0)), uEyeC: v(V4(.038, -.0115, 0, 0)), uLids: v(V4(1, 1, -.0085, 0)), uOver: v(.020) };
  }
  pal(p) { for (const k in p) { const i = SLOT.indexOf(k); if (i > 0) this.u.uPal.value[i].copy(hex(p[k])); } return this; }
  mat(vs, fs, outline) { return new THREE.ShaderMaterial({ uniforms: uniforms(this.u), defines: defs(outline ? { OUTLINE: 1 } : {}), vertexShader: HEAD_V + vs, fragmentShader: COMMON + SURF + fs, side: outline ? THREE.BackSide : THREE.FrontSide }); }
  material(outline) { return this.mat(BODY_V, BODY_F, outline); }
  faceMaterial(outline) { return this.mat(FACE_V, FACE_F, outline); }
}
