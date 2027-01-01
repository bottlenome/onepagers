// 主人公の頭(3D)を、ゲームの描画と衣装のまま回して見るためのもの
import * as T from 'three';
import { Engine } from '../../src/gfx/engine.js';
import { U as GU } from '../../src/gfx/env.js';
import { lib, Person, partsOf } from '../../src/anim/person.js';
import { heroSpec } from '../../src/data/cast.js';
import { head } from './head.js';
window.startHead=async(cv,say)=>{
  const SIZE=4.4e6; let got=0; const bytes=async u=>{ const r=await fetch(u); if(!r.ok) throw new Error(u+' '+r.status); const rd=r.body.getReader(), a=[]; for(;;){ const {done,value}=await rd.read(); if(done) break; a.push(value); got+=value.length; say(Math.min(.95,got/SIZE*.8+.1)); } return new Blob(a).arrayBuffer(); };
  say(.02); const e=new Engine(cv,matchMedia('(pointer:coarse)').matches?'medium':'high'); await lib.init('models/'); say(.08);
  const spec={...heroSpec({job:'warrior',look:{body:'A',hair:0,hc:0,eye:0,skin:0},eq:{}},{noWeapon:true}),head:null,hair:null,gear:[]}; await lib.need(partsOf(spec)); const p=new Person(spec); p.blink=9; p.t=0; p.ph=0; for(let i=0;i<30;i++) p.update(1/60,{vx:0,vz:0});
  { const g=p.meshes[0].geometry, m=g.attributes.aMat, pos=g.attributes.position, ix=g.index, o=[]; for(let i=0;i<ix.count;i+=3){ const a=[0,1,2].map(k=>ix.getX(i+k)); if(!a.every(k=>m.array[k*4+3]===5&&pos.getY(k)>1.38&&Math.abs(pos.getX(k))<.12)) o.push(...a); } g.setIndex(o); }   // 服についている古い首は外す
  e.scene.add(p.group); e.outdoor.visible=false; e.scene.background=new T.Color(.80,.80,.79);
  const data={meta:await (await fetch('m.json')).json(),bin:await bytes('m.bin'),face:'face.png',brow:'brow.png'}, h=await head(e.renderer,{game:true,data}), H=lib.info.H.A, J=lib.info.skels.A.find(b=>b[0]==='head')[2], hb=p.rig.b.head, s=.00046, k=s*hb.scale.x;
  h.root.scale.setScalar(s); h.U.sc.value=k; h.root.position.set(H[0]-J[0],H[1]-J[1],H[2]-J[2]-.012); hb.add(h.root); p.group.updateMatrixWorld(true);
  const eye=new T.Vector3().setFromMatrixPosition(h.root.matrixWorld), L=new T.Vector3(.5,.6,.6), up=e.env.update.bind(e.env), q=new T.Quaternion(); e.env.update=(dt,c)=>{ up(dt,c); GU.uSunDir.value.copy(L); };
  e.env.hour=10; e.env.frozen=true; e.env.setAir({grass:1},true); e.focus.set(0,1,0);
  const V={yaw:8.5,pitch:0,y:eye.y,dx:0,span:.6,eye,k,still:matchMedia('(prefers-reduced-motion:reduce)').matches}; let W=0,Hh=0;
  V.size=(w,hh)=>{ W=w; Hh=hh; e.resize(w,hh,Math.min(2,devicePixelRatio||1)); };
  V.draw=dt=>{ if(!W) return; if(!V.still) p.update(dt,{vx:0,vz:0}); const a=V.yaw*Math.PI/180,b=V.pitch*Math.PI/180,c=e.camera,d=9,fov=2*Math.atan(V.span/2/d); c.fov=fov*180/Math.PI; c.aspect=W/Hh; const r=[Math.cos(a),-Math.sin(a)]; c.position.set(Math.sin(a)*Math.cos(b)*d+r[0]*V.dx,V.y+Math.sin(b)*d,Math.cos(a)*Math.cos(b)*d+r[1]*V.dx); c.lookAt(r[0]*V.dx,V.y,r[1]*V.dx); c.updateProjectionMatrix();
    h.U.lpx.value=1.15*V.span/d/Hh; L.set(.56+.78*Math.sin(a),.50,.62*Math.cos(a)+.06).normalize(); p.group.updateMatrixWorld(true); h.root.getWorldQuaternion(q).invert(); h.U.L.value.copy(L).applyQuaternion(q); e.render(dt); };
  say(1); return V;
};
