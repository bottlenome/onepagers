// 空: 大気の色・雲・星・月・空の裂け目(終頁の塔の上)
import * as THREE from 'three';
import { uniforms } from './env.js';
import { COMMON } from './glsl.js';
export function makeSky() {
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute([-1, -1, 0, 3, -1, 0, -1, 3, 0], 3));
  const m = new THREE.ShaderMaterial({
    uniforms: uniforms({ uInv: { value: new THREE.Matrix4() } }), depthWrite: false, depthFunc: THREE.LessEqualDepth,
    vertexShader: `uniform mat4 uInv; varying vec3 vD; void main(){ vec4 a=uInv*vec4(position.xy,1.,1.); vD=a.xyz/a.w; gl_Position=vec4(position.xy,1.,1.); }`,
    fragmentShader: `${COMMON} varying vec3 vD; uniform vec4 uCloud; uniform vec3 uCloudLit,uCloudDark,uMoonDir; uniform float uStars,uRift,uBow;
      float cl(vec2 p){ return texture(uNoise,p).r*.58+texture(uNoise,p*2.13+vec2(uCloud.y*1.7,.1)).g*.27+texture(uNoise,p*5.1-vec2(uCloud.y*2.,.3)).r*.15; }
      void main(){ if(uPass>.5) discard; vec3 d=normalize(vD); vec3 c=skyBase(d); float up=max(d.y,0.);
        // 太陽と月
        float s=dot(d,uSunDir); float day=smoothstep(.35,.0,uStars);
        c+=uSunGlow*(smoothstep(.99945,.99975,s)*18.*day+pow(max(s,0.),900.)*2.2*day);
        float mo=dot(d,uMoonDir); if(uStars>.02){ float md=smoothstep(.99935,.99955,mo); vec3 mp=d-uMoonDir*mo; float cr=texture(uNoise,mp.xz*7.+mp.xy*5.).r; c=mix(c,vec3(.95,.97,1.05)*(.75+.5*cr)*1.5,md*uStars); c+=vec3(.35,.45,.8)*pow(max(mo,0.),220.)*.5*uStars;
          vec3 q=d*vec3(1.,1.,1.); vec2 st=vec2(atan(q.z,q.x),asin(q.y)); vec2 g=st*vec2(90.*cos(st.y),90.); vec2 id=floor(st*vec2(90.,90.)); vec2 f=fract(st*vec2(90.,90.))-.5; float r=h12(id); vec2 o=(h22(id+3.)-.5)*.7; float b=smoothstep(.10,.0,length((f-o)*vec2(cos(st.y),1.)))*step(.80,r)*(.35+.65*sin(uTime*(1.+r*3.)+r*40.)*.5+.3); c+=vec3(.8,.88,1.)*b*uStars*smoothstep(0.,.25,d.y)*1.5; float mw=texture(uNoise,vec2(d.x*.6+d.z*.25,d.y*.55+d.z*.4)).r; c+=vec3(.16,.17,.30)*smoothstep(.5,.78,mw)*uStars*smoothstep(.05,.5,d.y)*.5; }
        // 雲
        float ha=1./(up*1.15+.16); vec2 p=d.xz*ha*.115; p+=vec2(uCloud.y,uCloud.y*.6); float cov=mix(.62,.36,uCloud.x); float n=cl(p); float a=smoothstep(cov,cov+.16,n);
        if(a>.003){ vec2 ld=normalize(uSunDir.xz+vec2(1e-4))*.016*(1.-uSunDir.y*.6); float n2=cl(p+ld),n3=cl(p+ld*2.4); float den=sat((n2-cov)*3.6)*.6+sat((n3-cov)*3.)*.4; float li=exp(-den*1.9); float thick=smoothstep(cov+.04,cov+.34,n);
          vec3 cc=mix(uCloudDark,uCloudLit,li*(1.-thick*.35)); cc+=uSunGlow*pow(max(s,0.),7.)*(1.-thick)*.55*day; float hz=smoothstep(.015,.22,d.y); cc=mix(skyBase(d),cc,smoothstep(.0,.30,d.y)*.9+.1); c=mix(c,cc,a*hz*mix(.94,1.,uCloud.z)); }
        // 薄い高い雲
        float hi=texture(uNoise,d.xz/(up+.35)*vec2(.10,.34)+uCloud.y*.35).g; c=mix(c,uCloudLit,smoothstep(.52,.80,hi)*.30*smoothstep(.10,.4,d.y));
        // 虹: 日の反対側、42度の輪。外に淡い二本めと、あいだの暗い帯
        if(uBow>.01&&uSunDir.y>.02&&uSunDir.y<.72){ float q=degrees(acos(clamp(-dot(d,uSunDir),-1.,1.))); float t=(q-39.6)/3.4, t2=(q-50.)/4.6; vec3 rb=vec3(0.); if(t>0.&&t<1.) rb=clamp(vec3(1.35-abs(t-.86)*4.2,1.30-abs(t-.52)*4.0,1.30-abs(t-.18)*4.2),0.,1.)*smoothstep(0.,.16,t)*smoothstep(1.,.86,t); if(t2>0.&&t2<1.) rb+=.28*clamp(vec3(1.3-abs(t2-.14)*4.,1.3-abs(t2-.48)*4.,1.3-abs(t2-.82)*4.),0.,1.)*smoothstep(0.,.2,t2)*smoothstep(1.,.8,t2);
          float lo=smoothstep(-.01,.05,d.y)*mix(1.,.55,smoothstep(.1,.6,d.y)); c+=rb*rb*uBow*lo*.30*(lum(uSunCol)*.35+.25); if(q<39.6) c+=vec3(.05,.05,.045)*uBow*lo*smoothstep(20.,39.6,q); }
        // 裂け目: 空が紙のように破れ、下から白い地が見えている
        if(uRift>.01){ vec3 ax=normalize(vec3(640.,620.,-640.)-uCam); vec3 rt=normalize(cross(ax,vec3(0.,1.,0.))), u2=cross(rt,ax); float z=dot(d,ax); if(z>.45){ vec2 q=vec2(dot(d,rt),dot(d,u2))/z; float ang=.36; q=mat2(cos(ang),-sin(ang),sin(ang),cos(ang))*q; float y=q.y+.05;
            float path=.055*sin(y*4.3+.6)+.020*sin(y*11.+1.9); float ragL=(texture(uNoise,vec2(y*1.9,.13)).r-.5)*.085+(texture(uNoise,vec2(y*7.,.41)).g-.5)*.022, ragR=(texture(uNoise,vec2(y*1.7,.67)).g-.5)*.095+(texture(uNoise,vec2(y*6.3,.83)).r-.5)*.022;
            float w=.062*smoothstep(.60,.02,abs(y))*uRift; float xl=q.x-path+w+ragL*uRift, xr=path+w+ragR*uRift-q.x; float dd=min(xl,xr); float tip=smoothstep(.66,.50,abs(y));
            float curl=(.020+.022*texture(uNoise,vec2(y*3.1,.3)).r)*mix(.2,1.,uRift); float fib=texture(uNoise,q*vec2(5.,2.)).r*.6+texture(uNoise,q*21.).g*.4;
            float inn=smoothstep(.0,.0035,dd)*tip, lip=(smoothstep(-curl,-curl*.86,dd)*(1.-smoothstep(-.002,.002,dd)))*tip*smoothstep(.0008,.010,w); float day2=mix(.42,1.,sat(uSunDir.y*3.+lum(uSunCol)*.25));
            c+=vec3(1.,.95,.86)*exp(-max(-dd,0.)*17.)*.13*tip*uRift; c=mix(c,vec3(1.02,.985,.915)*(.86+.17*fib)*(.70+.30*day2)*(.93+.07*sin(uTime*.6+y*7.)),inn);
            float sd=sat((dd+curl)/curl); c=mix(c,mix(skyBase(d)*.55+vec3(.30,.28,.27)*day2,vec3(.90,.86,.78)*(.55+.45*day2),smoothstep(.1,.9,sd))*(.90+.14*fib),lip*.92); c=mix(c,c*.55,smoothstep(.012,.0,abs(dd-.004))*tip*.5*smoothstep(.0008,.010,w)); } }
        c=mix(c,vec3(.88,.84,.76),uBlankAll*.9);
        gl_FragColor=vec4(c,1.); }`,
  });
  const mesh = new THREE.Mesh(g, m); mesh.frustumCulled = false; mesh.renderOrder = 50; mesh.matrixAutoUpdate = false;
  const M = new THREE.Matrix4(); mesh.onBeforeRender = (r, s, cam) => { M.extractRotation(cam.matrixWorld).multiply(cam.projectionMatrixInverse); m.uniforms.uInv.value.copy(M); };
  return mesh;
}
