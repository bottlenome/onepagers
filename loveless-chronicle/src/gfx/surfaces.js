// 質感テクスチャ配列をGPUで作る。番号は docs/design.md の表と一致
import * as THREE from 'three';
export const LAYERS = 16, RES = 512;
const FRAG = /* glsl */`precision highp float; varying vec2 vUv; uniform float uL;
float hs(vec2 p,float P){ p=mod(p,P); vec3 q=fract(vec3(p.xyx)*.1031); q+=dot(q,q.yzx+33.33); return fract((q.x+q.y)*q.z); }
vec2 h2(vec2 p,float P){ return vec2(hs(p,P),hs(p+17.31,P+0.)); }
float vn(vec2 p,float P){ vec2 i=floor(p),f=fract(p); f=f*f*(3.-2.*f); return mix(mix(hs(i,P),hs(i+vec2(1,0),P),f.x),mix(hs(i+vec2(0,1),P),hs(i+vec2(1,1),P),f.x),f.y); }
float fb(vec2 u,float P,int o){ float a=.5,s=0.,n=0.; for(int i=0;i<7;i++){ if(i>=o) break; s+=a*vn(u*P,P); n+=a; a*=.5; P*=2.; } return s/n; }
vec3 vor(vec2 u,float P){ vec2 p=u*P,i=floor(p),f=fract(p); float a=9.,b=9.,id=0.; for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){ vec2 g=vec2(x,y); vec2 c=vec2(hs(i+g,P),hs(i+g+31.7,P)); float d=length(g+c*.86+.07-f); if(d<a){b=a;a=d;id=hs(i+g+7.7,P);} else if(d<b) b=d; } return vec3(a,b,id); }
// 高さと濃淡: x=高さ y=濃淡 z=粗さ
vec3 S(vec2 u){
  float n=fb(u,8.,5), f=fb(u+.31,32.,3);
  if(uL<.5) return vec3(.5,.5,.7);
  if(uL<1.5){ vec2 p=u*64.; float a=sin(p.x*3.14159*2.)*.5+.5, b=sin(p.y*3.14159*2.)*.5+.5; float w=mod(floor(p.x)+floor(p.y),2.)<1.?a:b; float h=w*.35+n*.6; return vec3(h,.47+n*.10-.05+w*.03,.9); }  // 布
  if(uL<2.5){ vec3 v=vor(u+n*.03,22.); float h=smoothstep(.0,.35,v.y-v.x); return vec3(h*.5+n*.5,.43+h*.06+(n-.5)*.22,.6); }     // 革
  if(uL<3.5){ float s=fb(vec2(u.x*1.,u.y*1.)*vec2(1.,1.),64.,2); float br=fb(vec2(u.x,u.y*8.),8.,4); return vec3(br*.25+s*.1,.46+(br-.5)*.14+(n-.5)*.12,.30+n*.12); } // 金属
  if(uL<4.5){ float pl=u.x*4.; float id=floor(pl); float e=abs(fract(pl)-.5)*2.; vec2 w=vec2(u.x*4.,u.y+hs(vec2(id,3.),4.)); float g=fb(vec2(w.x*4.,w.y*.5+n*.06),8.,5); float r=sin((u.x*4.+n*.7)*42.+g*9.)*.5+.5; float gap=smoothstep(.99,.90,e); return vec3((g*.6+r*.25)*gap,(.40+g*.16+hs(vec2(id,9.),4.)*.08-r*.05)*mix(.45,1.,gap),.75); } // 板
  if(uL<5.5){ float row=floor(u.y*8.); vec2 q=vec2(u.x*4.+.5*mod(row,2.)+hs(vec2(row,1.),8.)*.2,u.y*8.); vec2 c=floor(q),k=fract(q); vec2 d=min(k,1.-k)*vec2(2.,1.); float e=smoothstep(.03,.13,min(d.x,d.y)+ (n-.5)*.05); float t=hs(vec2(mod(c.x,4.),row),8.); return vec3(e*(.7+t*.2)+f*.22,(.40+t*.13+(n-.5)*.18)*mix(.62,1.,e),.85); } // 石積み
  if(uL<6.5){ vec2 q=vec2(u.x*10.,u.y*10.); float row=floor(q.y); q.x+=.5*mod(row,2.); vec2 k=fract(q); float cu=length(vec2(k.x-.5,(1.-k.y)*.62-.05)); float e=smoothstep(.56,.47,cu+(k.y<.35?0.:0.)); float t=hs(vec2(mod(floor(q.x),10.),row),10.); return vec3(k.y*.7*e+.1+f*.12,(.40+t*.16+(n-.5)*.10)*mix(.62,1.,e)*(1.05-k.y*.18),.7); } // 瓦
  if(uL<7.5){ float s=fb(u*1.,16.,5); float c=vor(u+n*.06,5.).y-vor(u+n*.06,5.).x; float cr=smoothstep(.0,.025,c+.012*f); return vec3(s*.5+cr*.12,.47+(s-.5)*.13-(1.-cr)*.05,.9); } // 漆喰
  if(uL<8.5){ float r=0.,a=.5; vec2 q=u; float P=4.; for(int i=0;i<5;i++){ r+=a*(1.-abs(vn(q*P,P)*2.-1.)); a*=.5; P*=2.; } vec3 v=vor(u+n*.05,6.); return vec3(r*.7+(v.y-v.x)*.35,.38+(r-.6)*.36+(v.z-.5)*.08+n*.10,.85); } // 岩
  if(uL<9.5){ float g=fb(vec2(u.x*3.+fb(u,4.,3)*.35,u.y*.6),8.,5); float c=1.-abs(g*2.-1.); c=pow(c,2.5); return vec3(1.-c,.50-c*.26+(n-.5)*.15,.95); } // 樹皮
  if(uL<10.5){ vec2 q=vec2(u.x*14.,u.y*14.); float row=floor(q.y); q.x+=.5*mod(row,2.); vec2 k=fract(q)-vec2(.5,.35); float d=length(k*vec2(1.05,.85)); float e=smoothstep(.62,.30,d); float t=hs(vec2(mod(floor(q.x),14.),row),14.); return vec3(e*.9+(.5-k.y)*.25,.34+e*.17+t*.06,.42); } // 鱗
  if(uL<11.5){ float g=fb(vec2(u.x*6.+fb(u,6.,3)*.5,u.y*1.),16.,4); return vec3(g,.40+g*.20,.95); } // 毛皮
  if(uL<12.5){ float g=fb(vec2(u.x*3.,u.y),8.,5); float p=smoothstep(.72,.8,vn(u*48.,48.)); return vec3(g*.6-p*.3,.44+(g-.5)*.2-p*.12,.6); } // 骨
  if(uL<13.5){ float g=fb(u,32.,4); vec3 v=vor(u,26.); return vec3(g*.6+(1.-v.x)*.3,.42+(g-.5)*.3+(v.z-.5)*.10,.95); } // 草土
  if(uL<14.5){ float fi=fb(vec2(u.x*2.,u.y*9.),16.,3); return vec3(n*.3+fi*.25,.485+(n-.5)*.06+(fi-.5)*.05,.95); } // 紙
  float g=fb(vec2(u.x*12.,u.y*.5+n*.02),8.,4); return vec3(g,.42+g*.16,.45); // 髪
}
void main(){ float e=1./512.; vec3 c=S(vUv); float hx=S(vUv+vec2(e,0.)).x, hy=S(vUv+vec2(0.,e)).x; vec2 g=-(vec2(hx,hy)-c.x)*(uL<.5?0.:9.); g/=sqrt(1.+dot(g,g)); gl_FragColor=vec4(g*.5+.5,c.y,c.z); }`;

export function makeSurfaces(renderer) {
  const rt = new THREE.WebGLArrayRenderTarget(RES, RES, LAYERS, { depthBuffer: false });
  Object.assign(rt.texture, { wrapS: THREE.RepeatWrapping, wrapT: THREE.RepeatWrapping, minFilter: THREE.LinearMipmapLinearFilter, magFilter: THREE.LinearFilter });     // 配列の描き先は作るときの設定を捨てるので、ここで入れ直す
  rt.texture.anisotropy = Math.min(8, renderer.capabilities.getMaxAnisotropy());
  const mat = new THREE.ShaderMaterial({ uniforms: { uL: { value: 0 } }, vertexShader: 'varying vec2 vUv; void main(){ vUv=uv; gl_Position=vec4(position.xy,0.,1.); }', fragmentShader: FRAG, depthTest: false, depthWrite: false });
  const q = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), mat), sc = new THREE.Scene(), cam = new THREE.Camera(); q.frustumCulled = false; sc.add(q);
  for (let i = 0; i < LAYERS; i++) { mat.uniforms.uL.value = i; rt.texture.generateMipmaps = i === LAYERS - 1; renderer.setRenderTarget(rt, i); renderer.render(sc, cam); }
  renderer.setRenderTarget(null); mat.dispose(); q.geometry.dispose(); return rt.texture;
}

// 継ぎ目のないノイズ(RGBA)
export function makeNoise(renderer) {
  const N = 512, rt = new THREE.WebGLRenderTarget(N, N, { depthBuffer: false, generateMipmaps: true, minFilter: THREE.LinearMipmapLinearFilter, magFilter: THREE.LinearFilter, wrapS: THREE.RepeatWrapping, wrapT: THREE.RepeatWrapping });
  const mat = new THREE.ShaderMaterial({ vertexShader: 'varying vec2 vUv; void main(){ vUv=uv; gl_Position=vec4(position.xy,0.,1.); }', depthTest: false, depthWrite: false, fragmentShader: /* glsl */`precision highp float; varying vec2 vUv;
  float hs(vec2 p,float P,float s){ p=mod(p,P)+s; vec3 q=fract(vec3(p.xyx)*.1031); q+=dot(q,q.yzx+33.33); return fract((q.x+q.y)*q.z); }
  vec2 gr(vec2 i,float P,float s){ float a=hs(i,P,s)*6.2832; return vec2(cos(a),sin(a)); }
  float gn(vec2 p,float P,float s){ vec2 i=floor(p),f=fract(p); vec2 u=f*f*f*(f*(f*6.-15.)+10.); return mix(mix(dot(gr(i,P,s),f),dot(gr(i+vec2(1,0),P,s),f-vec2(1,0)),u.x),mix(dot(gr(i+vec2(0,1),P,s),f-vec2(0,1)),dot(gr(i+vec2(1,1),P,s),f-vec2(1,1)),u.x),u.y); }
  float fb(vec2 u,float P,float s){ float a=.5,r=0.; for(int i=0;i<6;i++){ r+=a*gn(u*P,P,s); a*=.52; P*=2.; s+=7.; } return r; }
  float wo(vec2 u,float P){ vec2 p=u*P,i=floor(p),f=fract(p); float a=9.; for(int y=-1;y<=1;y++)for(int x=-1;x<=1;x++){ vec2 g=vec2(x,y); vec2 c=vec2(hs(i+g,P,3.),hs(i+g,P,11.)); a=min(a,length(g+c-f)); } return a; }
  void main(){ gl_FragColor=vec4(sat4(fb(vUv,4.,1.)),sat4(fb(vUv,6.,41.)),clamp(wo(vUv,10.),0.,1.),hs(floor(vUv*512.),512.,5.)); }`.replace('void main()', 'float sat4(float x){ return clamp(x*.95+.5,0.,1.); }\n  void main()') });
  const q = new THREE.Mesh(new THREE.PlaneGeometry(2, 2), mat), sc = new THREE.Scene(), cam = new THREE.Camera(); q.frustumCulled = false; sc.add(q);
  renderer.setRenderTarget(rt); renderer.render(sc, cam); renderer.setRenderTarget(null); mat.dispose(); return rt.texture;
}
