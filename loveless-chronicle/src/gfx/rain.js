// 雨脚: カメラのまわりの箱を回りつづける、細い墨と水の線
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON, COMMON_V, defs } from './glsl.js';

export class Rain {
  constructor(q) {
    this.max = q?.parts >= 1500 ? 1500 : q?.parts >= 1000 ? 950 : 520; const g = this.g = new THREE.InstancedBufferGeometry(), R = new Float32Array(this.max * 4); g.setAttribute('position', new THREE.Float32BufferAttribute([-1, 0, 0, 1, 0, 0, 1, 1, 0, -1, 1, 0], 3)); g.setIndex([0, 1, 2, 0, 2, 3]);
    let s = 9; const r = () => { s = s * 16807 % 2147483647; return s / 2147483647; }; for (let i = 0; i < R.length; i++) R[i] = r(); g.setAttribute('aR', new THREE.InstancedBufferAttribute(R, 4)); g.instanceCount = 0;
    const m = new THREE.ShaderMaterial({ transparent: true, depthWrite: false, side: THREE.DoubleSide, blending: THREE.CustomBlending, blendSrc: THREE.OneFactor, blendDst: THREE.OneMinusSrcAlphaFactor, blendEquation: THREE.AddEquation, defines: defs(), uniforms: uniforms({ uK: { value: 0 } }),
      vertexShader: `${COMMON_V} attribute vec4 aR; varying float vA; varying float vY; varying vec3 vW;
      void main(){ vec3 B=vec3(24.,14.,24.); vec3 f=vec3(uWind.x*2.6*min(uWind.z,1.6),-(15.+aR.w*6.),uWind.y*2.6*min(uWind.z,1.6));
        vec3 p=aR.xyz*B+f*mod(uTime,840.); p=mod(p-uCam+B*.5,B)-B*.5+uCam; vec3 d=normalize(f),v=p-uCam; float l=length(v); vec3 sd=normalize(cross(d,v/max(l,.01)));
        float w=.0035+l*.00075, L=.34+.5*aR.w; vec3 q=p+sd*position.x*w-d*position.y*L; vY=position.y; vA=smoothstep(.7,2.2,l)*(1.-smoothstep(8.5,12.,l)); vW=q; gl_Position=projectionMatrix*viewMatrix*vec4(q,1.); }`,
      fragmentShader: `${COMMON} uniform float uK; varying float vA; varying float vY; varying vec3 vW; void main(){ if(uPass>.5) discard; float a=vA*sin(vY*3.1416)*.34*uK; if(a<.004) discard; vec3 c=uHorizon*.55+uAmbSky*.55+vec3(.05); gl_FragColor=vec4(c*a,a*.8); }` });
    this.mesh = new THREE.Mesh(g, m); this.mesh.frustumCulled = false; this.mesh.renderOrder = 41; this.mesh.visible = false; this.mesh.matrixAutoUpdate = false; this.m = m;
  }
  set(k) { this.mesh.visible = k > .02; this.g.instanceCount = Math.floor(this.max * Math.min(1, k * 1.15)); this.m.uniforms.uK.value = Math.min(1, k * 1.4); }
}
