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
vec3 rotate(vec3 v){
 vec3 q=vec3(rot.x*v.x+rot.y*v.z,v.y,-rot.y*v.x+rot.x*v.z);
 return vec3(q.x, q.y*rot.z-q.z*rot.w,q.y*rot.w+q.z*rot.z);
}
void main(){
 N=rotate(n);C=pow(color,vec3(.454545));P=p;
 vec3 pos=rotate(p-vec3(0,lens.z,.003));
 pos.xy+=edge*N.xy;
 gl_Position=vec4(pos.xy*lens.xy+vec2(0,lens.w),-pos.z*.45+edge*.94,1.);
}`;
  const fs = `#version 300 es
precision highp float;
in vec3 N; in vec3 C; in vec3 P;
uniform float edge;
uniform int kind;
out vec4 result;
void main(){
 if(edge>0.){result=vec4(.125,.081,.145,1.);return;}
 vec3 n=normalize(N);
 float d=dot(n,normalize(vec3(-.47,.75,.69)));
 float rim=1.-max(0.,n.z);
 vec3 c=C;
 if(kind==1){ // skin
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
 }result=vec4(c,1.);
}`;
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
  let meshes = [],
    mode = 1,
    pose = 0,
    yaw = -0.47,
    pitch = 0,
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
            Face: 1,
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
    gl.viewport(0, 0, w, h);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    const height =
      ([0.373, 0.598, 2.05][mode] *
        Math.max(
          innerHeight <= 550 ? 1.15 : 1,
          phone ? 1.52 : 1,
          [0.78, 0.79, 0.46][mode] / r,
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
            ? Math.max((height / h) * 0.85, m.kind === 2 ? 0.00074 : 0.00069)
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
