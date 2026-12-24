// 海と川
import * as THREE from 'three';
import { U, uniforms } from './env.js';
import { COMMON, COMMON_V, GROUND, defs } from './glsl.js';
import { catmull } from '../core/util.js';

const FRAG = (river) => `${COMMON}${GROUND} varying vec3 vW; ${river ? 'varying vec2 vF; varying vec2 vFlow;' : ''}
  vec2 wv(vec2 p,float t){ vec2 a=texture(uNoise,p*.061+vec2(t*.011,t*.007)).rg-.5; vec2 b=texture(uNoise,p*.173+vec2(-t*.019,t*.013)).rg-.5; vec2 c=texture(uNoise,p*.47+vec2(t*.031,-t*.027)).rg-.5; return a*.9+b*.75+c*.42; }
  // 遠くの海は、同じ波の形が格子に並んで見える。向きと大きさを変えた波へ移し、強さにも大きなむらをつける
  vec2 wvs(vec2 p,float t,float d){ const mat2 A=mat2(.7986,.6018,-.6018,.7986),B=mat2(.9336,-.3584,.3584,.9336); float k=smoothstep(20.,240.,d); vec2 n=wv(p,t); if(k<=0.) return n; vec2 b=texture(uNoise,A*p*.0231+vec2(-t*.006,t*.005)).rg-.5, c=texture(uNoise,B*p*.0083+vec2(t*.0022,-t*.0017)).rg-.5; float w=.45+1.1*texture(uNoise,A*p*.0019+t*.0004).r; return mix(n,(n*.30+b*1.05+c*.85)*w,k); }
  void main(){ if(uPass>.5) discard; vec3 v=uCam-vW; float d=length(v); v/=d;
    vec2 e=abs(vW.xz); float inside=step(max(e.x,e.y),TS*.5-2.); float gh=inside>.5?heightAt(vW.xz):-14.; float dep=vW.y-gh; if(dep<-.02) discard;
    ${river ? `vec2 q=vF; float t=uTime; vec2 a=wv(vec2(q.x*1.,q.y*.45-t*1.5),t); vec2 dn=vec2(dot(a,vec2(vFlow.y,-vFlow.x)),dot(a,vFlow)); float fl=texture(uNoise,vec2(q.x*.12,q.y*.030-t*.075)).g;` : `vec2 dn=wvs(vW.xz,uTime,d); float fl=0.;`}
    float far=smoothstep(30.,700.,d); vec3 n=normalize(vec3(dn.x*mix(.62,.16,far)*(1.+uWet*.7),1.,dn.y*mix(.62,.16,far)*(1.+uWet*.7)));
    float sh=shadowAt(vW,vec3(0.,1.,0.))*cloudShade(vW); float day=lum(uSunCol)*.28+lum(uAmbSky)*.55;
    float vd=dep/max(.18,abs(v.y)*.8+.2); vec3 shal=lin(vec3(.36,.72,.66)),mid=lin(vec3(.12,.47,.58)),deepc=lin(vec3(.05,.22,.40)); ${river ? 'shal=lin(vec3(.40,.66,.55)); mid=lin(vec3(.17,.45,.47));' : ''}
    vec3 wc=mix(shal,mid,1.-exp(-dep*.55)); wc=mix(wc,deepc,1.-exp(-max(0.,dep-1.4)*.16)); wc*=uAmbSky*.78+uSunCol*(.13+.17*sh);
    float fr=.025+.975*pow(1.-sat(dot(n,v)),5.); fr=min(fr,.85); vec3 r=reflect(-v,n); r.y=abs(r.y); vec3 rc=skyBase(normalize(r+vec3(0.,.04,0.)));
    vec3 c=mix(wc,rc,fr); float sp=pow(sat(dot(n,normalize(v+uSunDir))),mix(420.,160.,far)); c+=uSunCol*sh*sp*(1.2+2.*far);
    // 岸の泡
    float nz=texture(uNoise,vW.xz*.16+uTime*.012).r, n2=texture(uNoise,vW.xz*.55-uTime*.02).g; float w1=.5+.5*sin(dep*5.2-uTime*.9+nz*8.);
    float foam=smoothstep(.42,.0,dep+(n2-.5)*.45)*.9+smoothstep(1.7,.2,dep)*smoothstep(.80,.97,w1)*smoothstep(.42,.62,n2)*.75; ${river ? 'foam=smoothstep(.30,.02,dep+(n2-.5)*.34)*.55+smoothstep(.60,.74,fl)*.16;' : ''}
    c=mix(c,vec3(.95,.97,.96)*(uAmbSky*.75+uSunCol*.24*sh),sat(foam));
    float al=sat(1.-exp(-vd*1.35)+.06); al=max(al,sat(foam)); al=mix(al,1.,fr*.6); al*=smoothstep(-.02,.10,dep);
    gl_FragColor=vec4(finish(c,vW,vec3(0.,1.,0.),v),al); }`;

export function makeWater(terrain) {
  const g = new THREE.Group(); g.matrixAutoUpdate = false;
  // 海: カメラを中心に広がる円盤
  const pos = [0, 0, 0], idx = [], RN = 40, SN = 72;
  for (let r = 0; r < RN; r++) { const R = 6 * Math.pow(1.19, r) + r * 2 - 5; for (let s = 0; s < SN; s++) { const a = s / SN * Math.PI * 2; pos.push(Math.cos(a) * R, 0, Math.sin(a) * R); } }
  for (let s = 0; s < SN; s++) idx.push(0, 1 + (s + 1) % SN, 1 + s);
  for (let r = 0; r < RN - 1; r++) for (let s = 0; s < SN; s++) { const a = 1 + r * SN + s, b = 1 + r * SN + (s + 1) % SN, c = a + SN, d = b + SN; idx.push(a, b, c, b, d, c); }
  const sg = new THREE.BufferGeometry(); sg.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); sg.setIndex(idx);
  const sea = new THREE.Mesh(sg, new THREE.ShaderMaterial({ defines: defs(), uniforms: uniforms(), transparent: true, depthWrite: true, side: THREE.DoubleSide, vertexShader: `${COMMON_V} varying vec3 vW; void main(){ vec3 p=position; p.xz+=uCam.xz; float d=length(position.xz); p.y=(sin(p.x*.11+uTime*.8)+sin(p.z*.13+uTime*.63))*.07*smoothstep(400.,60.,d); vW=p; gl_Position=projectionMatrix*viewMatrix*vec4(p,1.); }`, fragmentShader: FRAG(false) }));
  sea.frustumCulled = false; sea.renderOrder = 60; sea.matrixAutoUpdate = false; g.add(sea);
  // 川: 帯
  const rv = terrain.river; if (rv?.length > 1) {
    const P = [], F = [], D = [], I = [], W = 17; let acc = 0;
    for (let i = 0; i < rv.length; i++) {
      const a = rv[Math.max(0, i - 1)], b = rv[Math.min(rv.length - 1, i + 1)], dx = b[0] - a[0], dz = b[1] - a[1], l = Math.hypot(dx, dz) || 1, nx = -dz / l, nz = dx / l; if (i) acc += Math.hypot(rv[i][0] - rv[i - 1][0], rv[i][1] - rv[i - 1][1]);
      for (const s of [-1, -.33, .33, 1]) { P.push(rv[i][0] + nx * s * W, rv[i][2], rv[i][1] + nz * s * W); F.push(s * W, acc); D.push(dx / l, dz / l); }
      if (i) for (let k = 0; k < 3; k++) { const q = (i - 1) * 4 + k; I.push(q, q + 1, q + 4, q + 1, q + 5, q + 4); }
    }
    const rg = new THREE.BufferGeometry(); rg.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); rg.setAttribute('aF', new THREE.Float32BufferAttribute(F, 2)); rg.setAttribute('aD', new THREE.Float32BufferAttribute(D, 2)); rg.setIndex(I);
    const river = new THREE.Mesh(rg, new THREE.ShaderMaterial({ defines: defs(), uniforms: uniforms(), transparent: true, side: THREE.DoubleSide, vertexShader: `${COMMON_V} attribute vec2 aF,aD; varying vec3 vW; varying vec2 vF,vFlow; void main(){ vW=position; vF=aF; vFlow=aD; gl_Position=projectionMatrix*viewMatrix*vec4(position,1.); }`, fragmentShader: FRAG(true) }));
    river.frustumCulled = false; river.renderOrder = 59; river.matrixAutoUpdate = false; g.add(river);
  }
  // 水面の高さ(いちばん近い川の点から)
  const cell = new Map(), key = (x, z) => ((x + 1024) >> 5) * 64 + ((z + 1024) >> 5); (rv || []).forEach(p => { const k = key(p[0], p[1]); (cell.get(k) || cell.set(k, []).get(k)).push(p); });
  g.waterAt = (x, z) => {
    let best = 1e9, h = 0; for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) for (const p of cell.get(key(x + a * 32, z + b * 32)) || []) { const d = (p[0] - x) ** 2 + (p[1] - z) ** 2; if (d < best) { best = d; h = p[2]; } }
    return best < 17 * 17 ? Math.max(0, h) : 0;
  };
  return g;
}
