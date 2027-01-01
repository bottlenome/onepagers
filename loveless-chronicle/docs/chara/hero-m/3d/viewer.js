const $ = (s) => document.querySelector(s),
  canvas = $("canvas"),
  gl = canvas.getContext("webgl2", { alpha: true, antialias: true });

function fallback(message, retry = false) {
  document.body.classList.add("loading");
  $("#status").hidden = false;
  $("#load").textContent = message;
  $("#retry").hidden = !retry;
}
function choose(i) {
  const name = "ABC"[i];
  mark("#cast", i);
  $("#poster img").src = name + ".webp";
  $("#poster img").alt = $("#cast").children[i].innerText;
  $("#save").href = "Hero-" + name + ".glb";
}
function stills() {
  group("#cast", choose);
  fallback("3Dを表示できないため画像を表示中");
}
if (gl) {
  try {
    start();
  } catch (err) {
    console.error(err);
    stills();
  }
} else stills();
function start() {
  // Fixed portrait light in model space. One depth pass per model, also
  // while orbiting the camera. The expression decals must not cast shadows.
  const light = `
const vec3 key=normalize(vec3(-.55,.83,.83));
vec3 lightSpace(vec3 pos) {
 vec3 right=normalize(cross(vec3(0.,1.,0.),key));
 vec3 up=cross(key,right);
 vec3 p=pos-vec3(0.,1.49,0.);
 return vec3(dot(p,right)/.39,dot(p,up)/.39,-dot(p,key)/.64);
}`;
  const vs = `#version 300 es
layout(location=0) in vec3 p;
layout(location=1) in vec3 n;
layout(location=2) in vec3 color;
uniform vec4 rot;
uniform vec4 lens;
uniform float edge;
out vec3 N;
out vec3 C;
out vec3 P;
out vec3 modelNormal;
uniform bool depthPass;
${light}
vec3 rotate(vec3 v){
 vec3 q=vec3(rot.x*v.x+rot.y*v.z,v.y,-rot.y*v.x+rot.x*v.z);
 return vec3(q.x, q.y*rot.z-q.z*rot.w,q.y*rot.w+q.z*rot.z);
}
void main(){
 if(depthPass){gl_Position=vec4(lightSpace(p),1.);return;}
 modelNormal=n; N=rotate(n);C=pow(color,vec3(.454545));P=p;
 vec3 pos=rotate(p-vec3(0,lens.z,.003));
 pos.xy+=edge*N.xy;
 gl_Position=vec4(pos.xy*lens.xy+vec2(0,lens.w),-pos.z*.45+edge*.94,1.);
}`;
  const fs = `#version 300 es
precision highp float;
in vec3 N; in vec3 C; in vec3 P;
uniform float edge;
uniform int kind;
uniform bool toon;
uniform bool depthPass;
uniform highp sampler2D shadowMap;
in vec3 modelNormal;
${light}
out vec4 result;
vec3 initial() {
 vec3 n=normalize(N);
 float d=dot(n,normalize(vec3(-.47,.75,.69)));
 float rim=1.-max(0.,n.z);
 vec3 c=C;
 if(kind==1||kind==5){ // skin
 c*=mix(vec3(.84,.665,.66),vec3(1.),smoothstep(-.22,-.14,d));
 c*=.982+.03*max(d,0.);
 }else if(kind==2){
 float shade=.75+.16*smoothstep(-.1,.0,d)+.11*smoothstep(.39,.49,d);
 c*=vec3(shade,shade,shade*.92+.08);
 c+=vec3(.18,.14,.20)*smoothstep(.83,.89,d)*.33;
 c+=vec3(.13,.105,.16)*pow(clamp(rim,0.,1.),3.)*max(0.,n.y+.15);
 }else if(kind==3){
 c*=.67+.22*smoothstep(-.1,.04,d)+.12*smoothstep(.18,.65,d);
 c+=vec3(.18)*smoothstep(.88,.93,d)+vec3(.23)*smoothstep(.92,.98,dot(n,normalize(vec3(-.2,.4,1.))));
 }else if(kind==0){
 c*=.72+.15*smoothstep(-.23,-.12,d)+.16*smoothstep(.14,.52,d);
 }return c;
}
// Smooth the edge over about one screen pixel, keeping broad flat tones.
float band(float x,float threshold){
 float aa=max(.00015,fwidth(x)*.7);
 return smoothstep(threshold-aa,threshold+aa,x);
}
float shadowAt(vec3 m) {
 vec3 uv=lightSpace(P+.0011*m)*.5+.5;
 float extent=max(abs(uv.x-.5),abs(uv.y-.5));
 if(extent>.497 || uv.z<0. || uv.z>1.)return 0.;
 float occ=0.;
 vec2 texel=1./vec2(textureSize(shadowMap,0));
 for(int x=0;x<2;x++)for(int y=0;y<2;y++){
  float z=texture(shadowMap,uv.xy+(vec2(x,y)-.5)*texel).r;
  occ+=.25*smoothstep(.0018,.004,uv.z-z);
 }
 return occ*(1.-smoothstep(.43,.49,extent));
}
// Tapered triangular folds in local garment coordinates.
float fold(vec2 p,vec2 root,vec2 tip,float width) {
 vec2 axis=tip-root;
 float u=dot(p-root,axis)/dot(axis,axis);
 float v=dot(p-root,normalize(vec2(axis.y,-axis.x)));
 return band(min(u,1.-u),0.)*(1.-band(abs(v),width*min(1.-u,u*3.)));
}
vec3 cel(){
 vec3 m=normalize(modelNormal), n=normalize(N);
 float d=dot(m,key);
 float shadow=shadowAt(m);
 float rim=1.-clamp(n.z,0.,1.);
 float shine=dot(n,normalize(vec3(-.38,.56,.8)));
 vec3 c=C;
 if(kind==1||kind==5){
  // Protect the broad cheek plane. Use the cast shadow for the fringe and chin.
  vec2 offset=vec2((abs(P.x)-.049)*41.,(P.y-1.58)*73.);float cheek=.68*exp(-dot(offset,offset));
  float dark=max(1.-band(d,-.17),shadow);
  if(kind==5) {
   // Use the face's own coordinates for the jaw and nasal planes.
   // A literal nose shadow crosses the mouth on this stylised head.
   vec3 q=(P-vec3(0.,1.603,.006))/.000245;
   float jaw=(1.-band(d,-.267))*smoothstep(62.,124.,abs(q.x)+max(-q.y-307.,0.));
   float nose=band(q.x,0.)*(1.-band(abs(q.y+163.+.54*q.x)+abs(q.x-14.)*.59,16.));
   float fringe=shadow*max(smoothstep(30.,116.,q.y),smoothstep(220.,285.,abs(q.x)));
   dark=max(jaw,max(nose,fringe*.86));
  }
  c=mix(C*vec3(1.03,.985,.95),C*vec3(.87,.694,.7),dark);
  c+=vec3(.015,-.044,-.037)*cheek;
  c+=vec3(.09,.06,.035)*band(rim,.8)*band(n.y,-.24);
 }else if(kind==2){
  float dark=max(1.-band(d,.08),shadow);
  c=mix(C*vec3(1.05,1.01,1.03),C*vec3(.65,.59,.73),dark);
  c=mix(c,c*vec3(.74,.72,.87),1.-band(d,-.46));
  // Broken ribbon of light around the crown, cut by each lock's direction.
  float streak=abs(m.x*.62+m.z*.53);
  float line=m.y-.42+.14*m.x+.075*sin(108.*P.x+39.*P.z);
  line+=.09*sin(285.*P.x+180.*P.z);
  float glint=(1.-band(abs(line),.11+.075*streak))*band(d,.56)*(1.-shadow);
  c+=vec3(.09,.065,.07)*band(shine,.88)*(1.-dark);
  c=mix(c,vec3(1.,.83,.74),.28*glint);
  c+=vec3(.24,.17,.15)*band(rim,.72)*band(m.y,-.23);
 }else if(kind==3){
  // Two cool reflection bands and a sharp warm facet on the armour.
  float reflected=dot(n,normalize(vec3(-.52,.34,.82)));
  float lit=band(d,.08)*(1.-shadow);
  c*=mix(vec3(.54,.48,.62),vec3(.94,.9,.91),lit);
  c+=vec3(.13,.11,.13)*(band(reflected,.47)-band(reflected,.72));
  c+=vec3(.26,.23,.16)*band(reflected,.86)*(1.-shadow);
  c+=vec3(.31,.31,.28)*band(reflected,.963);
  c+=vec3(.3,.23,.16)*band(rim,.72);
 }else if(kind==0){
  float dark=max(1.-band(d,.23),shadow);
  c*=mix(vec3(1.06,.98,.92),vec3(.65,.53,.69),dark);
  c*=.82+.18*band(d,-.38);
  if(C.r>C.g*2. && P.z>0.){
    vec2 p=vec2(abs(P.x),P.y);
    float crease=fold(p,vec2(.163,1.322),vec2(.035,1.23),.018)
        +fold(p,vec2(.151,1.23),vec2(.045,1.194),.013)
        +fold(p,vec2(.139,1.35),vec2(.075,1.31),.009)
        +fold(p,vec2(.188,1.28),vec2(.168,1.39),.012);
    float bright=fold(p,vec2(.16,1.345),vec2(.051,1.245),.014)
        +fold(p,vec2(.144,1.404),vec2(.057,1.357),.012);
    c*=1.-.227*min(1.,crease);
    c+=vec3(.098,.059,.043)*bright*(1.-dark);
  }
  c+=vec3(.15,.083,.052)*band(rim,.76)*band(d,.01);
 }else{
  c*=1.-shadow*.065;
 }
 return c;
}
void main(){
 if(depthPass){result=vec4(0.);return;}
 if(edge>0.){result=toon?vec4(.17,.085,.148,1.):vec4(.125,.081,.145,1.);return;}
 result=vec4(toon?cel():initial(),1.);
}
`;
  let prog = gl.createProgram();
  for (let [type, src] of [
    [gl.VERTEX_SHADER, vs],
    [gl.FRAGMENT_SHADER, fs],
  ]) {
    let s = gl.createShader(type);
    gl.shaderSource(s, src);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS))
      throw Error(gl.getShaderInfoLog(s));
    gl.attachShader(prog, s);
  }
  gl.linkProgram(prog);
  if (!gl.getProgramParameter(prog, gl.LINK_STATUS))
    throw Error(gl.getProgramInfoLog(prog));
  gl.useProgram(prog);
  gl.enable(gl.DEPTH_TEST);
  const uniform = (n) => gl.getUniformLocation(prog, n),
    U = ["rot", "lens", "edge", "kind"].map(uniform);
  const depthPass = uniform("depthPass"),
    toonUniform = uniform("toon");
  const size = 1024;
  const depth = gl.createTexture(),
    shadow = gl.createFramebuffer();
  gl.bindTexture(gl.TEXTURE_2D, depth);
  gl.texStorage2D(gl.TEXTURE_2D, 1, gl.DEPTH_COMPONENT24, size, size);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.NEAREST);
  gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, gl.NEAREST);
  gl.bindFramebuffer(gl.FRAMEBUFFER, shadow);
  gl.framebufferTexture2D(
    gl.FRAMEBUFFER,
    gl.DEPTH_ATTACHMENT,
    gl.TEXTURE_2D,
    depth,
    0,
  );
  gl.drawBuffers([gl.NONE]);
  gl.readBuffer(gl.NONE);
  if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE)
    throw Error("Shadow buffer unavailable");
  gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  let toon = true;
  function captureDepth() {
    gl.bindTexture(gl.TEXTURE_2D, null);
    gl.bindFramebuffer(gl.FRAMEBUFFER, shadow);
    gl.viewport(0, 0, size, size);
    gl.clear(gl.DEPTH_BUFFER_BIT);
    gl.uniform1i(depthPass, 1);
    gl.disable(gl.CULL_FACE);
    for (const m of meshes) {
      if (m.kind === 4) continue;
      gl.bindVertexArray(m.vao);
      gl.drawElements(gl.TRIANGLES, m.count, gl.UNSIGNED_SHORT, 0);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    gl.bindTexture(gl.TEXTURE_2D, depth);
    gl.uniform1i(depthPass, 0);
  }
  let meshes = [],
    mode = 1,
    pose = 0,
    yaw = -0.58,
    pitch = -0.105,
    zoom = 1,
    auto = false;
  function openModel(bytes) {
    for (let m of meshes) {
      m.bufs.forEach((b) => gl.deleteBuffer(b));
      gl.deleteVertexArray(m.vao);
    }
    let off = new DataView(bytes).getUint32(12, true) + 20;
    let doc = JSON.parse(
      new TextDecoder().decode(new Uint8Array(bytes, 20, off - 20)),
    );
    function read(i) {
      let a = doc.accessors[i],
        b = doc.bufferViews[a.bufferView],
        t = a.type === "SCALAR" ? Uint16Array : Float32Array;
      return new t(
        bytes,
        off + 8 + b.byteOffset,
        a.count * (t === Float32Array ? 3 : 1),
      );
    }
    meshes = doc.meshes.map((m) => {
      let q = m.primitives[0],
        a = q.attributes,
        base = [read(a.POSITION), read(a.NORMAL), read(a.COLOR_0)];
      let vao = gl.createVertexArray(),
        bufs = [];
      gl.bindVertexArray(vao);
      function put(t, d) {
        let b = gl.createBuffer();
        bufs.push(b);
        gl.bindBuffer(t, b);
        gl.bufferData(t, d, gl.STATIC_DRAW);
      }
      base.forEach((d, i) => {
        put(gl.ARRAY_BUFFER, d);
        gl.enableVertexAttribArray(i);
        gl.vertexAttribPointer(i, 3, gl.FLOAT, false, 0, 0);
      });
      let idx = read(q.indices);
      put(gl.ELEMENT_ARRAY_BUFFER, idx);
      return {
        name: m.name,
        vao,
        count: idx.length,
        base,
        bufs,
        targets: q.targets?.map((t) => [read(t.POSITION), read(t.NORMAL)]),
        kind:
          {
            Face: 5,
            Ears: 1,
            Neck: 1,
            Locks: 2,
            Strands: 4,
            Crown: 2,
            Gold: 3,
            Steel: 3,
            Expression: 4,
            Details: 4,
          }[m.name] || 0,
      };
    });
    captureDepth();
    expression(pose);
    document.body.classList.remove("loading");
    $("#status").hidden = true;
  }
  function expression(i) {
    pose = i;
    mark("#pose", i);
    let m = meshes.find((m) => m.targets);
    if (!m) return;
    for (let j = 0; j < 2; j++) {
      let v = m.base[j];
      if (i) v = v.map((x, k) => x + m.targets[i - 1][j][k]);
      gl.bindBuffer(gl.ARRAY_BUFFER, m.bufs[j]);
      gl.bufferSubData(gl.ARRAY_BUFFER, 0, v);
    }
    draw();
  }
  function draw() {
    let w = canvas.width,
      h = canvas.height,
      r = w / h,
      phone = innerWidth <= 650 && innerHeight > 550;
    gl.uniform1i(toonUniform, toon);
    gl.viewport(0, 0, w, h);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    const height =
      ([0.373, 0.598, 2.05][mode] *
        Math.max(
          innerHeight <= 550 ? 1.15 : 1,
          phone ? (mode === 1 ? 1.29 : 1.52) : 1,
          [0.78, 0.61, 0.46][mode] / r,
        )) /
      zoom;
    gl.uniform4f(
      U[0],
      Math.cos(yaw),
      Math.sin(yaw),
      Math.cos(pitch),
      Math.sin(pitch),
    );
    gl.uniform4f(
      U[1],
      2 / height / r,
      2 / height,
      [1.62, 1.513, 0.878][mode],
      innerHeight <= 550 ? 0.11 : phone ? 0.03 : 0.052,
    );
    for (let edge of [true, false]) {
      if (edge) {
        gl.enable(gl.CULL_FACE);
        gl.cullFace(gl.FRONT);
      } else gl.disable(gl.CULL_FACE);
      for (let m of meshes) {
        if (edge && (m.kind === 4 || m.name === "Ears")) continue;
        gl.uniform1f(
          U[2],
          edge
            ? Math.max((height / h) * 0.85, m.kind === 2 ? 0.00074 : 0.00069) *
                (toon ? 1.42 : 1)
            : 0,
        );
        gl.uniform1i(U[3], m.kind);
        gl.bindVertexArray(m.vao);
        gl.drawElements(gl.TRIANGLES, m.count, gl.UNSIGNED_SHORT, 0);
      }
    }
  }
  function resize() {
    let k = Math.min(devicePixelRatio, 2);
    canvas.width = innerWidth * k;
    canvas.height = innerHeight * k;
    draw();
  }
  window.onresize = resize;
  resize();
  // Keep the selected portrait visible until its own model is ready.
  let pending;
  async function select(i) {
    choose(i);
    pending?.abort();
    const controller = new AbortController();
    pending = controller;
    fallback("3Dを読み込み中…");
    const timeout = setTimeout(() => controller.abort(), 30000);
    try {
      const response = await fetch($("#save").href, {
        signal: controller.signal,
      });
      if (!response.ok) throw Error(response.statusText);
      const data = await response.arrayBuffer();
      if (controller === pending) openModel(data);
    } catch (err) {
      if (controller !== pending) return;
      fallback("3Dの読み込みに失敗しました", true);
      $("#retry").onclick = () => select(i);
    } finally {
      clearTimeout(timeout);
    }
  }
  canvas.addEventListener("webglcontextlost", () => {
    spin(false);
    pending?.abort();
    pending = null;
    stills();
  });
  function view(i) {
    mode = i;
    zoom = 1;
    mark("#view", i);
    draw();
  }
  group("#style", (i) => {
    toon = i === 1;
    mark("#style", i);
    draw();
  });
  mark("#style", 1);
  group("#cast", select);
  group("#pose", expression);
  group("#view", view);
  function spin(on) {
    auto = on;
    $("#spin").classList.toggle("on", on);
    cancelAnimationFrame(frame);
    if (on) frame = requestAnimationFrame(tick);
  }
  let prev = 0,
    frame;
  function tick(t) {
    if (auto) {
      yaw -= Math.min(t - prev, 48) * 0.00065;
      prev = t;
      draw();
      frame = requestAnimationFrame(tick);
    }
  }
  $("#spin").onclick = () => spin(!auto);
  $("#home").onclick = canvas.ondblclick = () => {
    spin(false);
    yaw = pitch = 0;
    zoom = 1;
    draw();
  };
  let ptr = new Map(),
    dist = () =>
      Math.hypot(
        ...["clientX", "clientY"].map(
          (k) => [...ptr.values()][0][k] - [...ptr.values()][1][k],
        ),
      );
  canvas.onpointerdown = (e) => {
    spin(false);
    canvas.setPointerCapture(e.pointerId);
    ptr.set(e.pointerId, e);
  };
  canvas.onpointermove = (e) => {
    const p = ptr.get(e.pointerId);
    if (!p) return;
    if (ptr.size === 2) {
      let d = dist();
      ptr.set(e.pointerId, e);
      if (d) zoom = Math.max(0.51, Math.min(3, (zoom * dist()) / d));
    } else {
      yaw += (e.clientX - p.clientX) * 0.009;
      pitch = Math.max(
        -0.95,
        Math.min(0.95, pitch + (e.clientY - p.clientY) * 0.008),
      );
      ptr.set(e.pointerId, e);
    }
    draw();
  };
  canvas.onpointerup = canvas.onpointercancel = (e) => ptr.delete(e.pointerId);
  canvas.onwheel = (e) => {
    e.preventDefault();
    zoom = Math.max(0.51, Math.min(3, zoom * Math.exp(-0.001 * e.deltaY)));
    draw();
  };
  view(1);
  select(2);
}
function mark(id, i) {
  document.querySelectorAll(id + " button").forEach((b, j) => {
    b.classList.toggle("on", i === j);
    b.setAttribute("aria-pressed", i === j);
  });
}
function group(id, fn) {
  document
    .querySelectorAll(id + " button")
    .forEach((b, i) => (b.onclick = () => fn(i)));
}
