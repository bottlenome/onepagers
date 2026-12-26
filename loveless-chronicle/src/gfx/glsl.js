// 全材質で共有する GLSL の部品
export const FLAGS = { soft: 0 };   // 画質による切替(材質を作る前に決める)
export const defs = d => ({ ...(FLAGS.soft ? { SHADOW_SOFT: 1 } : {}), ...d });
export const NOISE = /* glsl */`
uniform sampler2D uNoise;            // R:なめらかなfbm G:別のfbm B:細胞模様 A:白色雑音
float h12(vec2 p){ vec3 q=fract(vec3(p.xyx)*.1031); q+=dot(q,q.yzx+33.33); return fract((q.x+q.y)*q.z); }
vec2 h22(vec2 p){ vec3 q=fract(vec3(p.xyx)*vec3(.1031,.1030,.0973)); q+=dot(q,q.yzx+33.33); return fract((q.xx+q.yz)*q.zy); }
`;

// 頂点・画素の両方で使える部分
export const COMMON_V = /* glsl */`
precision highp float; precision highp int; precision highp sampler2DShadow; precision highp sampler2DArray;
#define PI 3.14159265
uniform float uTime, uPass;          // uPass=1 は影の描画
uniform vec3 uCam;
uniform float uLinePx;               // 輪郭線のいちばん細い幅(見こむ角度)。これより細いと、線が切れて点々になる
uniform float uLineHard;             // 1: 画素のふちをならさない画質。細く仕立てた線(毛先やすそ)も、いちばん細い幅より細くしない
float lineK(float d, float w){ return max(1.,uLinePx*d/max(w,1e-6)); }          // その幅まで太らせる倍率。太らせた線は、地の色へ寄せて薄くする
uniform vec3 uSunDir, uSunCol, uAmbSky, uAmbGnd;
uniform vec3 uZenith, uHorizon, uSunGlow;
uniform vec4 uFog;                   // 濃さ, 高さ減衰, 基準の高さ, 上限
uniform vec3 uFogTint;
uniform highp sampler2DShadow uShadow;
uniform mat4 uShadowM[2];
uniform vec4 uShadowP;               // 1/解像度, 強さ, 近い段の半径, 遠い段の半径
uniform vec3 uShadowC;
uniform vec4 uLightP[10]; uniform vec4 uLightC[10]; uniform int uLightN;
uniform vec4 uBlank[6]; uniform int uBlankN; uniform float uBlankAll; uniform vec4 uColorWave;
uniform vec4 uWind;                  // 向きxz, 強さ, 時刻
uniform float uWet; uniform vec4 uFill; uniform vec3 uFillC;   // uFill: 人の顔を起こす、やわらかい補助光(向き, 強さ)
${NOISE}
float sat(float x){ return clamp(x,0.,1.); }
vec3 lin(vec3 c){ return c*c*(c*.305306+.682171)+c*.012522; }
float lum(vec3 c){ return dot(c,vec3(.2126,.7152,.0722)); }

// ---- 余白 ----  理由を失った場所は紙になる
float blankAmt(vec3 wp){
  float b=uBlankAll; float n=texture(uNoise,wp.xz*.021).r*.6+texture(uNoise,wp.xz*.11+wp.y*.05).g*.4;
  for(int i=0;i<6;i++){ if(i>=uBlankN) break; vec4 s=uBlank[i]; float d=length((wp-s.xyz)*vec3(1.,.55,1.)); b=max(b,1.-smoothstep(s.w*.80,s.w,d+(n-.5)*s.w*.55)); }
  if(uColorWave.w>0.){ float d=length(wp.xz-uColorWave.xz); b*=smoothstep(uColorWave.w-14.,uColorWave.w+4.,d+(n-.5)*30.); }
  return b;
}
`;

// 画素シェーダー用(COMMON_V を含む)
export const COMMON = COMMON_V + /* glsl */`
uniform vec4 uCut;                   // 主人公の位置, 透かす円の半径(0=透かさない)
// カメラと主人公のあいだをふさぐ物を、網点で透かす。足もとと、見通しより下の床は残す。頭より高い所の屋根や軒は、カメラのすぐ手前なら広く透かす
void cutaway(vec3 p, vec3 n){
  if(uCut.w<.05) return; vec3 d=uCut.xyz-uCam; float L=length(d); d/=L; vec3 q=p-uCam; float t=dot(q,d); if(t>L-.9||p.y<uCut.y-1.) return; vec3 o=q-d*t; if(n.y>.7&&o.y<0.&&p.y<uCut.y+.3) return;
  float k=max(smoothstep(uCut.w*.5,uCut.w,length(o)*L/max(t,.3)),smoothstep(L-2.,L-.9,t)); if(p.y>uCut.y+.3) k=min(k,smoothstep(1.,3.2,length(q))); if(k<1.&&fract(52.9829189*fract(dot(gl_FragCoord.xy,vec2(.06711056,.00583715))))>max(k,.06)) discard;
}
// 空のおおまかな色(霧と反射にも使う)
vec3 skyBase(vec3 d){
  float y=max(d.y,0.); float t=1.-exp(-y*3.4);
  vec3 c=mix(uHorizon,uZenith,t);
  float s=max(dot(d,uSunDir),0.);
  c+=uSunGlow*(pow(s,5.)*.22+pow(s,48.)*.55)*(1.-t*.55);
  return c;
}
vec3 applyFog(vec3 col, vec3 wp){
  vec3 v=wp-uCam; float d=length(v); vec3 dir=v/max(d,1e-3);
  float hf=exp(-max(0.,(uCam.y+wp.y)*.5-uFog.z)*uFog.y);
  float f=1.-exp(-pow(d*uFog.x*mix(.55,1.6,hf),1.25)); f=min(f,uFog.w);
  vec3 fc=skyBase(normalize(vec3(dir.x,abs(dir.y)*.35+.02,dir.z)))*uFogTint;
  return mix(col,fc,f);
}
// 影(二段)
float shadowTap(vec3 s){ return texture(uShadow,s); }
float shadowAt(vec3 wp, vec3 n){
  if(uShadowP.y<=0.) return 1.;
  float ndl=sat(dot(n,uSunDir)); float r=length(wp.xz-uShadowC.xz);
  float res=1.; float fade=smoothstep(uShadowP.w*.82,uShadowP.w*.98,r);
  if(fade<1.){
    int c = r<uShadowP.z*.92 ? 0 : 1;
    float off=(c==0?uShadowP.z*.0025:uShadowP.w*.0021)*(1.7-ndl);
    vec4 sp=uShadowM[c]*vec4(wp+n*off,1.); vec3 q=sp.xyz;
    q.z-=(c==0?.0005:.0011);
    vec2 t=vec2(uShadowP.x*.5,uShadowP.x);
    float a=0.;
    #ifdef SHADOW_SOFT
    for(int y=-1;y<=1;y++) for(int x=-1;x<=1;x++) a+=shadowTap(vec3(q.xy+vec2(x,y)*t,q.z))*(x==0?2.:1.)*(y==0?2.:1.); a/=16.;
    #else
    a=(shadowTap(q)*2.+shadowTap(vec3(q.xy+vec2(t.x,t.y)*.75,q.z))+shadowTap(vec3(q.xy-vec2(t.x,t.y)*.75,q.z))+shadowTap(vec3(q.xy+vec2(t.x,-t.y)*.75,q.z))+shadowTap(vec3(q.xy+vec2(-t.x,t.y)*.75,q.z)))/6.;
    #endif
    res=mix(a,1.,fade);
  }
  return mix(1.,res,uShadowP.y);
}
float cloudShade(vec3 wp){
  vec2 p=wp.xz*.0011+uWind.xy*uTime*.0032; float n=texture(uNoise,p).r*.65+texture(uNoise,p*2.7+.3).r*.35;
  return mix(1.,smoothstep(.36,.60,n)*.62+.38,sat(uSunDir.y*3.));
}
// 点光源
vec3 pointLights(vec3 wp, vec3 n, float wrap){
  vec3 s=vec3(0.);
  for(int i=0;i<10;i++){ if(i>=uLightN) break;
    vec3 d=uLightP[i].xyz-wp; float l2=dot(d,d); float r=uLightP[i].w; float a=sat(1.-l2/(r*r)); a*=a;
    if(a<=0.) continue; float nl=dot(n,d)*inversesqrt(l2+1e-4);
    s+=uLightC[i].rgb*a*sat((nl+wrap)/(1.+wrap))/(1.+l2*.08);
  } return s;
}
vec3 toPaper(vec3 lit, vec3 wp, vec3 n, vec3 v){
  float g=texture(uNoise,wp.xz*.35+wp.y*.31).g; vec3 paper=vec3(.86,.82,.73)*(.93+.1*g);
  float l=lum(lit)/(lum(lit)+.35); vec2 sc=gl_FragCoord.xy*.33;
  float hatch=smoothstep(.36,.10,l+.10*sin(sc.x+sc.y+g*5.))*.55+smoothstep(.22,.03,l+.09*sin(sc.x-sc.y+g*4.))*.5;
  float rim=smoothstep(.34,.10,abs(dot(n,v)))*.75;
  return mix(paper,vec3(.075,.062,.095),sat(max(hatch,rim))*.85);
}
// 仕上げ: 余白と霧
vec3 finish(vec3 col, vec3 wp, vec3 n, vec3 v){
  float b=blankAmt(wp);
  if(b>.002){ float e=smoothstep(.02,.35,b)*(1.-smoothstep(.45,.95,b)); vec3 p=toPaper(col,wp,n,v); col=mix(col,p,smoothstep(.18,.8,b)); col=mix(col,vec3(.05,.04,.08),e*.35*smoothstep(.4,.62,texture(uNoise,wp.xz*.4+wp.y*.4).r)); }
  return applyFog(col,wp);
}
`;

// 質感テクスチャ(配列)の参照。三方向から貼る
export const SURF = /* glsl */`
uniform sampler2DArray uSurf;        // RG:法線 B:濃淡 A:粗さ
vec4 surfTri(vec3 p, vec3 n, float layer, float scale){
  vec3 w=pow(abs(n),vec3(5.)); w/=w.x+w.y+w.z; p*=scale; vec4 r=vec4(0.);
  if(w.x>.02) r+=texture(uSurf,vec3(p.zy,layer))*w.x;
  if(w.y>.02) r+=texture(uSurf,vec3(p.xz,layer))*w.y;
  if(w.z>.02) r+=texture(uSurf,vec3(p.xy,layer))*w.z;
  return r;
}
vec3 surfBump(vec3 p, vec3 n, float layer, float scale, float k){
  vec3 w=pow(abs(n),vec3(5.)); w/=w.x+w.y+w.z; p*=scale; vec3 g=vec3(0.);
  if(w.x>.02){ vec2 t=texture(uSurf,vec3(p.zy,layer)).rg*2.-1.; g+=vec3(0.,t.y,t.x)*w.x; }
  if(w.y>.02){ vec2 t=texture(uSurf,vec3(p.xz,layer)).rg*2.-1.; g+=vec3(t.x,0.,t.y)*w.y; }
  if(w.z>.02){ vec2 t=texture(uSurf,vec3(p.xy,layer)).rg*2.-1.; g+=vec3(t.x,t.y,0.)*w.z; }
  return normalize(n+g*k);
}
`;

// 地面の色。地形と草で共有する
export const GROUND = /* glsl */`
uniform highp sampler2D uHeight; uniform sampler2D uCtrlA, uCtrlB, uTNormal;
const float TS=1536., TR=1024.;
float hTexel(ivec2 i){ return texelFetch(uHeight,clamp(i,ivec2(0),ivec2(1023)),0).r; }
float heightAt(vec2 xz){ vec2 u=(xz+TS*.5)/TS*TR-.5; vec2 f=fract(u); ivec2 i=ivec2(floor(u));
  return mix(mix(hTexel(i),hTexel(i+ivec2(1,0)),f.x),mix(hTexel(i+ivec2(0,1)),hTexel(i+ivec2(1,1)),f.x),f.y); }
vec2 mapUV(vec2 xz){ return (xz+TS*.5)/TS; }
vec3 terrainN(vec2 xz){ vec2 t=texture(uTNormal,mapUV(xz)).rg*2.-1.; return normalize(vec3(t.x,sqrt(max(.02,1.-dot(t,t))),t.y)); }
struct Gnd{ vec3 col; float grass; float rock; float road; float layer; };
Gnd ground(vec2 xz, float h, vec3 n){
  vec4 A=texture(uCtrlA,mapUV(xz)), B=texture(uCtrlB,mapUV(xz)); Gnd g;
  vec4 n1=texture(uNoise,xz*.0061), n2=texture(uNoise,xz*.047+.37), n3=texture(uNoise,xz*.31);
  float big=n1.r, mid=n2.r, fine=n3.g;
  vec3 gr=mix(vec3(.36,.50,.17),vec3(.56,.62,.24),smoothstep(.32,.68,big*.6+mid*.4));
  gr=mix(gr,vec3(.27,.43,.19),smoothstep(.55,.3,mid)*.5);
  vec3 fo=mix(vec3(.17,.31,.15),vec3(.31,.38,.17),smoothstep(.35,.7,mid)); fo=mix(fo,vec3(.33,.25,.15),smoothstep(.52,.68,n2.g)*.65);
  vec3 wa=mix(vec3(.66,.47,.31),vec3(.80,.64,.44),smoothstep(.3,.7,mid)); wa=mix(wa,vec3(.55,.52,.27),smoothstep(.58,.70,n1.g)*.6);
  vec3 de=mix(vec3(.21,.18,.29),vec3(.16,.26,.27),smoothstep(.35,.65,mid)); de=mix(de,vec3(.38,.24,.45),smoothstep(.60,.72,n2.g)*.55);
  vec3 mo=mix(vec3(.43,.47,.26),vec3(.55,.52,.40),smoothstep(.38,.6,mid*.6+fine*.4));
  float pl=sat(1.-B.r-B.g-B.b-B.a);
  vec3 c=(gr*pl+fo*B.r+wa*B.g+de*B.b+mo*B.a)/max(pl+B.r+B.g+B.b+B.a,.001);
  g.grass=pl+B.r*.72+B.a*.42+B.b*.34+B.g*.10*smoothstep(.55,.66,n1.g)*4.;
  // 高い所は雪
  float snow=smoothstep(150.,185.,h+mid*30.)*smoothstep(.55,.78,n.y);
  // 砂浜
  float sand=smoothstep(2.7,1.3,h+(fine-.5)*1.2)*step(-20.,h); c=mix(c,mix(vec3(.78,.70,.50),vec3(.88,.81,.62),fine),sand); g.grass*=1.-smoothstep(3.4,2.2,h);
  // 道
  float rd=smoothstep(.34,.62,A.r+(fine-.5)*.42); vec3 rc=mix(vec3(.60,.49,.34),vec3(.71,.60,.43),fine); rc=mix(rc,vec3(.80,.62,.44),B.g*.4); rc=mix(rc,vec3(.34,.30,.36),B.b*.8);
  c=mix(c,rc,rd); g.grass*=1.-smoothstep(.08,.40,A.r+(fine-.5)*.15); g.road=rd;
  // 岩肌
  float steep=1.-n.y; float rk=smoothstep(.19,.40,steep+(mid-.5)*.16+(fine-.5)*.10);
  float bandN=n1.g*9.+mid*2.2; float strata=.90+.13*smoothstep(-.55,.75,sin(h*.42+bandN))+.07*sin(h*1.05+bandN*2.1)*smoothstep(.35,.6,big)+.12*(n3.r-.5);
  vec3 rcA=mix(vec3(.58,.55,.52),vec3(.47,.46,.49),mid); rcA=mix(rcA,mix(vec3(.74,.50,.36),vec3(.84,.64,.46),smoothstep(.2,.8,sin(h*.21+bandN*.5)*.5+.5)),B.g); rcA=mix(rcA,vec3(.33,.29,.42),B.b); rcA=mix(rcA,vec3(.42,.47,.37),B.r*.55);
  c=mix(c,rcA*strata,rk); g.rock=rk; g.grass*=1.-smoothstep(.10,.28,steep);
  c=mix(c,vec3(.93,.95,1.),snow); g.grass*=1.-snow;
  c*=mix(1.,.72,A.a*.6*(1.-sand*.5)); // ぬれた土
  g.col=lin(c); g.layer=rk>.5?8.:13.; return g;
}
`;
