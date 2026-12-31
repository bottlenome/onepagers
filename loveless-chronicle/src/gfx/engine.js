// 描画エンジンの組み立て
import { LOD } from './lod.js';
import * as THREE from 'three';
import { U, Env } from './env.js';
import { makeSurfaces, makeNoise } from './surfaces.js';
import { Terrain } from './terrain.js';
import { makeSky } from './sky.js';
import { Grass } from './grass.js';
import { Flora } from './flora.js';
import { makeWater } from './water.js';
import { Pipeline, QUALITY } from './pipeline.js';
import { FLAGS } from './glsl.js';

export class Engine {
  constructor(canvas, quality = 'medium') {
    this.qname = quality; this.q = { ...QUALITY[quality] }; LOD.k = this.q.lod; FLAGS.soft = this.q.soft; this.renderer = new THREE.WebGLRenderer({ canvas, antialias: false, alpha: false, powerPreference: 'high-performance', preserveDrawingBuffer: false });
    this.renderer.debug.checkShaderErrors = true; U.uNoise.value = makeNoise(this.renderer); U.uSurf.value = makeSurfaces(this.renderer);
    this.scene = new THREE.Scene(); this.scene.matrixWorldAutoUpdate = true; this.camera = new THREE.PerspectiveCamera(50, 1, .12, 3200); this.env = new Env(); this.pipe = new Pipeline(this.renderer, this.q); this.focus = new THREE.Vector3(); this.frustum = new THREE.Frustum(); this.outdoor = new THREE.Group(); this.scene.add(this.outdoor);
  }
  async loadWorld(url, shape) {
    this.terrain = await Terrain.load(url, shape); this.sky = makeSky(); this.grass = new Grass(this.terrain, this.q); this.flora = new Flora(this.terrain, this.q); this.water = makeWater(this.terrain);
    this.outdoor.add(this.terrain.mesh, this.grass.group, this.flora.group, this.water); this.scene.add(this.sky);
  }
  // 遊びながら画質を変える。影のふちの柔らかさ(材質に焼きこむ)だけは、次に開いたときから
  setQuality(name) {
    if (name === this.qname) return; this.qname = name; Object.assign(this.q, QUALITY[name]); LOD.k = this.q.lod; this.pipe.requality(); const G = this.grass; if (!G) return;
    this.outdoor.remove(G.group); G.dispose(); this.grass = new Grass(this.terrain, this.q); this.outdoor.add(this.grass.group);
  }
  resize(w, h, dpr) { this.camera.aspect = w / h; this.camera.updateProjectionMatrix(); this.pipe.resize(w, h, dpr); }
  render(dt) {
    const c = this.camera; c.updateMatrixWorld(); this.env.update(dt, c.position); this.frustum.setFromProjectionMatrix(new THREE.Matrix4().multiplyMatrices(c.projectionMatrix, c.matrixWorldInverse));
    if (this.outdoor.visible) { this.terrain.update(c, this.frustum, this.q.detail); this.grass.update(c, this.frustum); this.flora.update(c); }
    this.pipe.p.exposure = this.env.exposure; this.pipe.p.sat = this.env.air.sat * this.env.saturation; this.pipe.render(this.scene, c, this.focus, dt);
  }
}
