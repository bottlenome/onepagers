// 直し頁(tools/script/page)を、にせの保存先につないで開く
import { createServer } from 'http'; import { readFileSync } from 'fs'; import { createRequire } from 'module';
import { build } from '../../tools/script/draft.mjs';
// 絵: o.shots(join.mjs の出す先)があれば本物を、なければ、動きの行ごとに小さな無地の絵を出す
export async function openPage(o = {}) {
  const html = readFileSync(new URL('../../tools/script/page/index.html', import.meta.url), 'utf8'), D = build().D, json = JSON.stringify(D), ids = D.lines.filter((l, i) => l.k === 'act' || l.s !== D.lines[i - 1]?.s).map(l => l.id), shots = o.shots ? readFileSync(o.shots + '/shots.json') : JSON.stringify(ids), dot = 'UklGRhoAAABXRUJQVlA4TA4AAAAvAAAAAAcQEf0PRET/Aw==';
  const srv = createServer((q, r) => { const im = q.url.match(/^\/shots\/([\w.-]+)\.json$/); if (im) { if (o.noPics) { r.statusCode = 404; return r.end(); } r.setHeader('content-type', 'application/json'); return r.end(o.shots ? readFileSync(`${o.shots}/shots/${im[1]}.json`) : JSON.stringify(Object.fromEntries(ids.filter(i => i.startsWith(im[1] + '-')).map(i => [i, dot])))); } const j = q.url.includes('shots.json') ? shots : q.url.includes('script.json') ? json : null; r.setHeader('content-type', j ? 'application/json' : 'text/html; charset=utf-8'); r.end(j ?? html); }); await new Promise(r => srv.listen(0, r));
  const { chromium } = createRequire(import.meta.url)('playwright'), b = await chromium.launch(), ctx = await b.newContext({ viewport: { width: 1200, height: 860 }, ...o.ctx }), page = await ctx.newPage(), errs = []; page.on('pageerror', e => errs.push(e.message)); page.on('console', m => m.type() === 'error' && !/ERR_|Failed to load/.test(m.text()) && errs.push(m.text()));
  if (o.db !== false) await page.addInitScript(seed => {
    const K = 'fake-db', load = () => JSON.parse(sessionStorage.getItem(K) || JSON.stringify(seed)), S = new Set(); let M = load(); const save = () => { sessionStorage.setItem(K, JSON.stringify(M)); for (const f of S) f(); };
    const snap = c => ({ docs: Object.keys(M).filter(k => k.startsWith(c + '/')).map(k => ({ id: k.slice(c.length + 1), data: () => M[k] })), metadata: { fromCache: false } }), wait = ms => new Promise(r => setTimeout(r, ms));
    const db = { collection: c => ({ onSnapshot(f) { const g = () => f(snap(c)); S.add(g); setTimeout(g, 80); return () => S.delete(g); } }), doc: k => { if (k.split('/').length % 2) throw new TypeError('path ' + k); return { async set(v) { await wait(30); if (window.failDb) throw { code: 'resource_exhausted' }; M[k] = JSON.parse(JSON.stringify(v)); save(); }, async delete() { await wait(30); delete M[k]; save(); } }; } };
    window.fake = { all: () => M, put: (k, v) => { M[k] = v; save(); } }; window.claude = { use: async n => n === 'db' ? db : null };
  }, o.seed || {});
  await page.goto(`http://127.0.0.1:${srv.address().port}/${o.hash || ''}`); await page.waitForSelector('.ln, .person', { timeout: 15000 }); await page.waitForTimeout(250);
  return { page, errs, close: async () => { await b.close(); srv.close(); } };
}
