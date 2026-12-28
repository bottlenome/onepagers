// 直し頁(tools/script/page)を、にせの保存先につないで開く
import { createServer } from 'http'; import { readFileSync } from 'fs'; import { createRequire } from 'module';
import { pageJson, extract } from '../../tools/script/script.mjs';
export async function openPage(o = {}) {
  const html = readFileSync(new URL('../../tools/script/page/index.html', import.meta.url), 'utf8'), json = pageJson(extract());
  const srv = createServer((q, r) => { const f = q.url.match(/(plans|plots)\.json/)?.[0], j = f ? readFileSync(new URL('../../tools/script/page/' + f, import.meta.url)) : q.url.includes('script.json') ? json : null; r.setHeader('content-type', j ? 'application/json' : 'text/html; charset=utf-8'); r.end(j ?? html); }); await new Promise(r => srv.listen(0, r));
  const { chromium } = createRequire(import.meta.url)('playwright'), b = await chromium.launch(), ctx = await b.newContext({ viewport: { width: 1200, height: 860 }, ...o.ctx }), page = await ctx.newPage(), errs = []; page.on('pageerror', e => errs.push(e.message)); page.on('console', m => m.type() === 'error' && !/ERR_|Failed to load/.test(m.text()) && errs.push(m.text()));
  if (o.db !== false) await page.addInitScript(seed => {
    const K = 'fake-db', load = () => JSON.parse(sessionStorage.getItem(K) || JSON.stringify(seed)), S = new Set(); let M = load(); const save = () => { sessionStorage.setItem(K, JSON.stringify(M)); for (const f of S) f(); };
    const snap = c => ({ docs: Object.keys(M).filter(k => k.startsWith(c + '/')).map(k => ({ id: k.slice(c.length + 1), data: () => M[k] })), metadata: { fromCache: false } }), wait = ms => new Promise(r => setTimeout(r, ms));
    const db = { collection: c => ({ onSnapshot(f) { const g = () => f(snap(c)); S.add(g); setTimeout(g, 80); return () => S.delete(g); } }), doc: k => { if (k.split('/').length % 2) throw new TypeError('path ' + k); return { async set(v) { await wait(30); if (window.failDb) throw { code: 'resource_exhausted' }; M[k] = JSON.parse(JSON.stringify(v)); save(); }, async delete() { await wait(30); delete M[k]; save(); } }; } };
    window.fake = { all: () => M, put: (k, v) => { M[k] = v; save(); } }; window.claude = { use: async n => n === 'db' ? db : null };
  }, o.seed || {});
  await page.goto(`http://127.0.0.1:${srv.address().port}/${o.hash || ''}`); await page.waitForSelector('.ln, .person, .pl', { timeout: 15000 }); await page.waitForTimeout(250);
  return { page, errs, close: async () => { await b.close(); srv.close(); } };
}
