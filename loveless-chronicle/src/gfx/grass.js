// 草原: カメラの近くだけに草の株を敷きつめる。色は地面と同じ式から取る
import * as THREE from 'three';
import { U, uniforms } from './env.js';
import { COMMON, COMMON_V, GROUND, defs } from './glsl.js';
import { rng } from '../core/util.js';
const PUSH = Array.from({ length: 6 }, () => new THREE.Vector4(0, -999, 0, 0));
export const grassPush = PUSH;

function tile(count, size, width, height, seed, flowers) {
  const r = rng(seed), pos = [], root = [], idx = []; let v = 0;
  for (let i = 0; i < count; i++) {
    const x = r() * size, z = r() * size, a = r() * 6.283, h = height * (.62 + r() * .7), w = width * (.75 + r() * .5), hue = r(), fl = r() < flowers ? 1 : 0;
    // 1株 = 5頂点の細い葉(花は先に小さな面をつける)
    const put = (s, t) => { pos.push(s * w * (1 - t * .85), t, a); root.push(x, z, h * (fl ? 1.12 : 1), hue + fl * 2); };
    put(-1, 0); put(1, 0); put(-1, .55); put(1, .55); put(0, 1); idx.push(v, v + 1, v + 2, v + 1, v + 3, v + 2, v + 2, v + 3, v + 4); v += 5;
    if (fl) for (let q = 0; q < 1; q++) { const b = a; for (const [sx, sy] of [[-1, 0], [1, 0], [1, 1], [-1, 1]]) { pos.push(sx, 2 + sy, b); root.push(x, z, h * 1.12, hue + 4); } idx.push(v, v + 1, v + 2, v, v + 2, v + 3); v += 4; }
  }
  const g = new THREE.InstancedBufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3)); g.setAttribute('aRoot', new THREE.Float32BufferAttribute(root, 4)); g.setIndex(idx); return g;
}

export class Grass {
  constructor(terrain, q) {
    this.t = terrain; this.group = new THREE.Group(); this.group.matrixAutoUpdate = false;
    this.rings = q.grass.map(([count, size, range, w, h, fl], i) => {
      const g = tile(count, size, w, h, 100 + i, fl), max = 900, at = new THREE.InstancedBufferAttribute(new Float32Array(max * 3), 3); at.setUsage(THREE.DynamicDrawUsage); g.setAttribute('aTile', at); g.instanceCount = 0;
      const prev = i ? q.grass[i - 1][2] : 0;
      const m = new THREE.Mesh(g, this.mat(size, range, prev)); m.frustumCulled = false; m.renderOrder = 8; m.matrixAutoUpdate = false; this.group.add(m); return { g, at, size, range, prev, max };
    });
  }
  dispose() { for (const m of this.group.children) { m.geometry.dispose(); m.material.dispose(); } }
  mat(size, range, prev) {
    return new THREE.ShaderMaterial({ defines: defs(),
      side: THREE.DoubleSide, uniforms: uniforms({ uPush: { value: PUSH }, uSize: { value: size }, uRange: { value: new THREE.Vector2(prev, range) } }),
      vertexShader: `${COMMON_V}${GROUND} attribute vec4 aRoot; attribute vec3 aTile; uniform vec4 uPush[6]; uniform float uSize; uniform vec2 uRange; varying vec3 vW,vC,vN; varying float vT; varying vec3 vF;
        void main(){ vF=vec3(0.); vec2 l=aRoot.xy; float rot=aTile.z; if(rot>.5&&rot<1.5) l=vec2(uSize-l.y,l.x); else if(rot>1.5&&rot<2.5) l=uSize-l; else if(rot>2.5) l=vec2(l.y,uSize-l.x);
          vec2 xz=aTile.xy+l; float d=length(xz-uCam.xz); gl_Position=vec4(2.,2.,2.,1.); vT=0.; vC=vec3(0.); vN=vec3(0.,1.,0.); vW=vec3(0.);
          float fade=smoothstep(uRange.y,uRange.y*.74,d); if(uRange.x>0.) fade*=smoothstep(uRange.x*.74,uRange.x,d);
          if(fade<=.01) return; float h=heightAt(xz); vec3 n=terrainN(xz); Gnd g=ground(xz,h,n); float rnd=h12(xz*7.13);
          float cl=smoothstep(.25,.62,texture(uNoise,xz*.034).g*.7+texture(uNoise,xz*.16).r*.3); float keep=g.grass*(.55+.6*cl); if(rnd>keep||fade<rnd*.6) return;
          float b=blankAmt(vec3(xz.x,h,xz.y)); float ht=aRoot.z*mix(.62,1.22,cl)*mix(.6,1.,g.grass)*sat(fade*1.4)*(1.-b*.9); ht*=mix(.16,1.,smoothstep(.5,2.,length(vec3(xz.x,h+.3,xz.y)-uCam)));   // カメラの鼻先の草は低くする
          if(ht<.03) return;
          float fl=floor(aRoot.w*.5+.01); float hue=fract(aRoot.w); float t=position.y>1.5?1.:position.y; float a=position.z+aTile.x; vec2 dir=vec2(cos(a),sin(a));
          float gust=texture(uNoise,xz*.012-uWind.xy*uTime*.055).r; float sw=(.10+.55*smoothstep(.42,.72,gust))*uWind.z+sin(uTime*2.6+xz.x*.7+xz.y*.5+hue*6.)*.06;
          vec2 bend=uWind.xy*sw*ht*.62+dir*ht*.22*(hue-.35); float fold=1.;
          for(int i=0;i<6;i++){ vec3 q=vec3(xz.x,h,xz.y)-uPush[i].xyz; float r=uPush[i].w; if(r<=0.) continue; float k=sat(1.-length(q)/r); bend+=normalize(q.xz+1e-3)*k*ht*1.1; fold-=k*.55; }
          vec3 p=vec3(xz.x,h-.03,xz.y); float tt=t*t; p.xz+=bend*tt; p.y+=ht*t*fold*(1.-.28*tt*min(dot(bend,bend)/(ht*ht+.01),1.4));
          vec3 vd=normalize(uCam-p); 
          if(position.y>1.5){ float s=.058*(.8+hue*.5); vF=vec3(position.x,(position.y-2.5)*2.,1.+floor(hue*3.)); vec3 rt=normalize(cross(vd,vec3(0.,1.,0.))); vec3 u2=normalize(cross(rt,vd)); if(position.z>50.) s=0.; p+=(rt*position.x+u2*(position.y-2.5)*2.)*s+vec3(0.,s*.4,0.); }
          else { vec2 side=normalize(vec2(-vd.z,vd.x)); side=normalize(mix(dir,side*sign(dot(side,dir)+.001),.65)); p.xz+=side*position.x*(1.+d*.018); }
          vec3 gc=g.col; vec3 tip=gc*vec3(1.16,1.20,1.08)+lin(vec3(.08,.11,.05))*.5; tip=mix(tip,gc*vec3(1.75,1.45,.95),smoothstep(.70,1.,hue)*.7); tip=mix(tip,gc*vec3(.86,1.04,.95),smoothstep(.35,.0,hue)*.6); vC=mix(gc*.74,tip,tt*.95+.03);
          if(position.y>1.5){ float k=fract(hue*7.+floor(texture(uNoise,xz*.02).r*9.)*.37); vec3 pc=k<.34?vec3(.98,.96,.90):k<.62?vec3(.98,.82,.30):k<.84?vec3(.72,.60,.92):vec3(.95,.52,.45); vC=lin(pc)*1.05; }
          vN=normalize(n+vec3(dir.x,0.,dir.y)*.22+vec3(bend.x,0.,bend.y)*.5); vT=t; vW=p; gl_Position=projectionMatrix*viewMatrix*vec4(p,1.); }`,
      fragmentShader: `${COMMON} varying vec3 vW,vC,vN; varying float vT; varying vec3 vF;
        void main(){ if(uPass>.5) return; float ce=0.; if(vF.z>.5){ float r=length(vF.xy),a=atan(vF.y,vF.x); float k=vF.z<1.5?.70+.26*cos(a*5.):vF.z<2.5?.72+.22*abs(cos(a*3.)):.80+.12*cos(a*8.); if(r>k) discard; ce=smoothstep(.34,.24,r); } vec3 v=normalize(uCam-vW); vec3 n=normalize(vN); float sh=shadowAt(vW,n)*cloudShade(vW); float nl=sat((dot(n,uSunDir)+.3)/1.3); float back=pow(sat(dot(-v,uSunDir)),4.)*vT;
          vec3 bc=mix(vC,lin(vec3(.95,.74,.22)),ce); vec3 c=bc*(uSunCol*sh*(nl*.92+back*.5)+mix(uAmbGnd,uAmbSky,.72)*(.62+.38*vT)+pointLights(vW,n,.6)); c+=uSunCol*sh*pow(sat(dot(n,normalize(v+uSunDir))),24.)*.035*vT;
          gl_FragColor=vec4(finish(c,vW,n,v),1.); }`,
    });
  }
  update(cam, frustum) {
    const box = new THREE.Box3(), cx = cam.position.x, cz = cam.position.z;
    for (const r of this.rings) {
      const s = r.size, i0 = Math.floor((cx - r.range) / s), i1 = Math.floor((cx + r.range) / s), j0 = Math.floor((cz - r.range) / s), j1 = Math.floor((cz + r.range) / s); let n = 0;
      for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) {
        const x = i * s, z = j * s, dx = Math.max(x - cx, 0, cx - x - s), dz = Math.max(z - cz, 0, cz - z - s), d = Math.hypot(dx, dz); if (d > r.range || Math.hypot(Math.max(Math.abs(x - cx), Math.abs(x + s - cx)), Math.max(Math.abs(z - cz), Math.abs(z + s - cz))) < r.prev * .74) continue;
        const h = this.t.height(x + s / 2, z + s / 2); box.min.set(x, h - s * .8 - 1, z); box.max.set(x + s, h + s * .8 + 1.5, z + s); if (!frustum.intersectsBox(box)) continue; if (n >= r.max) break;
        r.at.array[n * 3] = x; r.at.array[n * 3 + 1] = z; r.at.array[n * 3 + 2] = (Math.abs(i * 7 + j * 13) % 4); n++;
      }
      r.g.instanceCount = n; r.at.needsUpdate = true;
    }
  }
}
