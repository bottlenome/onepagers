// 登場人物の顔(3D)を、ゲームの描画と衣装のまま回して見るためのもの。頭はゲームと同じ anim/toon.js
import * as T from 'three';
import { Engine } from '../../src/gfx/engine.js';
import { U as GU } from '../../src/gfx/env.js';
import { lib, Person, partsOf } from '../../src/anim/person.js';
import { heroSpec, TOONS, OPENERS as O } from '../../src/data/cast.js';
TOONS.on=1; const sp=(job,look)=>()=>heroSpec({job,look,eq:{}},{noWeapon:true});
export const PEOPLE=[['hero','主人公',sp('warrior',{...O.hero,bare:1})],['kanna','カンナ',sp('warrior',O.kanna)],['carrier','荷運び',O.carrier],...O.five.map(([job,look],i)=>['adv'+i,'冒険者'+'①②③④⑤'[i],sp(job,look)])];
if(typeof window!=='undefined') window.startHead=async(cv,say)=>{
  say(.05); const e=new Engine(cv,matchMedia('(pointer:coarse)').matches?'medium':'high'); await lib.init('models/'); say(.3);
  e.outdoor.visible=false; e.scene.background=new T.Color(.80,.80,.79); e.env.hour=10; e.env.frozen=true; e.env.setAir({grass:1},true); e.focus.set(0,1,0);
  const L=new T.Vector3(.5,.6,.6), up=e.env.update.bind(e.env); e.env.update=(dt,c)=>{ up(dt,c); GU.uSunDir.value.copy(L); };
  const calm=matchMedia('(prefers-reduced-motion: reduce)'), V={people:PEOPLE.map(p=>p.slice(0,2)),tilt:0,at:0,yaw:8.5,pitch:0,y:1.6,dx:0,span:.6,eye:new T.Vector3(),k:1}; let W=0,Hh=0,p=null,mood='neutral',want='';
  V.who=async id=>{ want=id; const s=PEOPLE.find(q=>q[0]===id)[2](); await lib.need(partsOf(s)); if(want!==id) return; if(p){ e.scene.remove(p.group); p.dispose(); } p=new Person(s); p.face=mood; e.scene.add(p.group); for(let i=0;i<40;i++){ p.blink=9; p.update(1/30,{vx:0,vz:0}); } p.group.updateMatrixWorld(true); const r=p.th.root; V.eye.setFromMatrixPosition(r.matrixWorld); V.k=r.getWorldScale(new T.Vector3()).x; V.body=p; };
  V.face=k=>{ mood=k; if(p) p.face=k; }; V.blink=()=>{ if(p) p.blink=0; };
  V.size=(w,hh)=>{ W=w; Hh=hh; e.resize(w,hh,Math.min(2,devicePixelRatio||1)); };
  V.draw=dt=>{ if(!W||!p) return; if(calm.matches) p.blink=9;   /* 動きを減らす設定の人には、まばたきをしない */ p.update(dt,{vx:0,vz:0}); const a=V.yaw*Math.PI/180,b=V.pitch*Math.PI/180,c=e.camera,d=9,r=[Math.cos(a),-Math.sin(a)],dx=V.dx; c.fov=2*Math.atan(V.span/2/d)*180/Math.PI; c.aspect=W/Hh;
    c.position.set(Math.sin(a)*Math.cos(b)*d+r[0]*dx,V.y+Math.sin(b)*d,Math.cos(a)*Math.cos(b)*d+r[1]*dx); c.lookAt(r[0]*dx,V.y,r[1]*dx); c.updateProjectionMatrix(); L.set(.56+.78*Math.sin(a),.50,.62*Math.cos(a)+.06).normalize(); e.render(dt); };
  await V.who('hero'); say(1); return V;
};
