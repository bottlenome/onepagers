// src/ を dist/ にまとめる。--serve で開発用サーバー、--watch で監視
import * as esbuild from 'esbuild';
import { createServer } from 'node:http';
import { readFile, stat } from 'node:fs/promises';
import { extname, join, normalize } from 'node:path';
import { fileURLToPath } from 'node:url';
const root = fileURLToPath(new URL('..', import.meta.url)), arg = new Set(process.argv.slice(2));
const opt = { entryPoints: { game: join(root, 'src/main.js'), style: join(root, 'src/ui/style.css') }, external: ['*.woff2'], bundle: true, format: 'esm', target: ['es2022'], outdir: join(root, 'dist'), minify: !arg.has('--dev'), sourcemap: arg.has('--dev') ? 'inline' : false, legalComments: 'eof', charset: 'utf8', logLevel: 'info' };
if (arg.has('--watch')) { const c = await esbuild.context(opt); await c.watch(); } else { const r = await esbuild.build(opt); if (r.warnings.length) { console.error(`NG 警告 ${r.warnings.length}件(同じ名前の重複など、動かしてみるまで気づけない間違いのことが多いので、必ず直す)`); process.exit(1); } }
if (arg.has('--serve')) {
  const T = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.json': 'application/json', '.mp3': 'audio/mpeg', '.woff2': 'font/woff2', '.png': 'image/png', '.webp': 'image/webp', '.svg': 'image/svg+xml' }, port = +(process.env.PORT || 8123);
  createServer(async (q, s) => { try { let p = normalize(decodeURIComponent(q.url.split('?')[0])).replace(/^(\.\.[/\\])+/, ''); if (p.endsWith('/')) p += 'index.html'; const f = join(root, '..', p); if ((await stat(f)).isDirectory()) { s.writeHead(302, { location: p + '/' }); return s.end(); } const b = await readFile(f); s.writeHead(200, { 'content-type': T[extname(f)] || 'application/octet-stream', 'cache-control': 'no-store' }); s.end(b); } catch { s.writeHead(404); s.end('not found'); } }).listen(port, () => console.log(`http://localhost:${port}/loveless-chronicle/`));
}
