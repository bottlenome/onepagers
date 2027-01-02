// 台本の絵を撮る:  node tools/script/shots/shoot.mjs <出す先のフォルダ> [場面の名(n1.1,n3 など)…] [--part 1/3] [--only 行のid]
// 出す先に <場面>-<番号>.webp と、場面ごとの <場面>.json(行のid → ファイル名)を置く
import * as esbuild from 'esbuild';
import { createServer } from 'node:http';
import { readFile } from 'node:fs/promises';
import { mkdirSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { extname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { build } from '../draft.mjs';
const { chromium } = createRequire(import.meta.url)('playwright'), root = fileURLToPath(new URL('../../../', import.meta.url)), A = process.argv.slice(2), flag = k => { const i = A.indexOf(k); return i < 0 ? null : A.splice(i, 2)[1]; };
const part = (flag('--part') || '1/1').split('/').map(Number), only = flag('--only')?.split(','), [out, ...pick] = A; if (!out) { console.log('shoot.mjs <出す先> [場面…] [--part 1/3]'); process.exit(1); } mkdirSync(out, { recursive: true });
const { D } = build(), want = D.scenes.filter(s => !pick.length || pick.some(p => s.id === p || s.id.startsWith(p + '.'))), mine = want.filter((_, i) => i % part[1] === part[0] - 1);
const js = (await esbuild.build({ entryPoints: [join(root, 'tools/script/shots/stage.js')], bundle: true, format: 'esm', write: false, target: ['es2022'] })).outputFiles[0].text, page0 = `<!DOCTYPE html><meta charset=utf-8><style>html,body{margin:0;background:#000}canvas{display:block;width:100vw;height:100vh}#ui{display:none}</style><canvas id=cv></canvas><div id=ui></div><script type=module src=/stage.js></script>`;
const T = { '.html': 'text/html', '.js': 'text/javascript', '.json': 'application/json' }, srv = createServer(async (q, s) => { const u = decodeURIComponent(q.url.split('?')[0]); if (u === '/') { s.setHeader('content-type', 'text/html; charset=utf-8'); return s.end(page0); } if (u === '/stage.js') { s.setHeader('content-type', 'text/javascript'); return s.end(js); } try { const b = await readFile(join(root, u)); s.setHeader('content-type', T[extname(u)] || 'application/octet-stream'); s.end(b); } catch { s.statusCode = 404; s.end(); } });
await new Promise(r => srv.listen(0, r)); const t0 = Date.now(), sec = () => ((Date.now() - t0) / 1000).toFixed(0) + '秒';
const b = await chromium.launch({ args: ['--use-angle=swiftshader', '--enable-unsafe-swiftshader', '--ignore-gpu-blocklist'] }), p = await b.newPage({ viewport: { width: 800, height: 450 } }); p.on('console', m => { if (m.type() === 'error' && !/GPU stall|404/.test(m.text())) console.log('  !', m.text().slice(0, 300)); });
let M = {}; const cnt = {}; let cur = ''; await p.exposeFunction('__got', (id, s) => { const n = (cnt[cur] = (cnt[cur] || 0) + 1), f = `${cur}-${String(n).padStart(2, '0')}.webp`; writeFileSync(join(out, f), Buffer.from(s, 'base64')); M[id] = f; });
await p.goto(`http://localhost:${srv.address().port}/`); await p.waitForFunction('window.__ready||window.__fail', null, { timeout: 170000 }); const bad = await p.evaluate('window.__fail'); if (bad) { console.log(bad); process.exit(1); } console.log('開いた', sec()); let ng = 0;
for (const s of mine) { cur = s.id; M = {}; const L = D.lines.filter(l => l.s === s.id).map(({ id, k, t }) => ({ id, k, t })), r = await p.evaluate(([a, b, c]) => window.__shoot(a, b, c), [s.id, L, only]).catch(e => ({ bad: [String(e).slice(0, 400)] })); ng += r.bad?.length || 0; if (!only) writeFileSync(join(out, s.id + '.json'), JSON.stringify(M)); console.log(s.id, s.title, r.miss ? '絵の指定がない' : (r.n || 0) + '枚', sec(), ...(r.bad || []).map(x => '\n   ' + x), ...(r.err || []).slice(0, 2).map(x => '\n   err ' + x.slice(0, 220))); }
await b.close(); srv.close(); process.exit(ng ? 1 : 0);
