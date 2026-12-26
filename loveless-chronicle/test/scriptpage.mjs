// 直し頁を実際に押して、直しが保存先に入り、ソースへ書き戻せるところまで
import { readFileSync } from 'fs';
import { openPage } from './lib/scriptpage.mjs'; import { extract, apply, SRC } from '../tools/script/script.mjs';
const bad = [], ok = (c, m) => { if (!c) bad.push(m); }, D = extract(), id = t => D.lines.find(l => l.text === t).id, row = t => `.ln[data-id="${id(t)}"]`;
const P = await openPage(), { page } = P, db = () => page.evaluate(() => window.fake.all()), rest = () => page.waitForTimeout(900);
const A = 'カブはもともと白いのにね。', B = '平気、っていうのは、うそかも。', C = '畑のハンスさんがね、カブが白くなったって騒いでたの。', E = 'おはよう。今日は、風が強いよ。';
// 書きかえる・足す・ひとこと
await page.click(row(A) + ' .tx'); await page.fill('#ed-text', 'カブって最初から白いじゃん。'); await page.fill('#ed-note', '子どもっぽく'); await page.click(row(A) + ' [data-do=add]'); await page.fill('#add-text-0', 'ねえ?'); await rest(); let M = (await db())['lines/' + id(A)]; ok(M?.now === 'カブって最初から白いじゃん。' && M.was === A && M.note === '子どもっぽく' && M.add[0].text === 'ねえ?' && M.add[0].who === 'lila', '書きかえの保存 ' + JSON.stringify(M));
await page.click(row(A) + ' [data-do=close]'); ok((await page.textContent(row(A) + ' ins')).includes('最初から'), '直した文が見えない');
// 任せる・印・消す・戻す
await page.click(row(B) + ' .ask'); await page.click(row(C) + ' .tx'); await page.click(row(C) + ' [data-do=mark]'); await page.click(row(C) + ' [data-do=close]'); await page.click(row(E) + ' .tx'); await page.click(row(E) + ' [data-do=cut]'); await rest(); M = await db(); ok(M['lines/' + id(B)]?.ask && M['lines/' + id(C)]?.ask && M['lines/' + id(C)].marks[0] === 'AIっぽい' && M['lines/' + id(E)]?.cut, '印の保存 ' + JSON.stringify(M));
await page.click(row(C) + ' .ask'); await page.click(row(C) + ' .tx'); await page.click(row(C) + ' [data-do=undo]'); await rest(); ok(!(await db())['lines/' + id(C)], '元に戻しても残る');
// 注文と、よし
await page.fill('#m-scene', '会話を半分に'); await page.check('#m-all'); await rest(); ok((await db())['memos/scene.ch1.wake']?.text === '会話を半分に' && (await db())['memos/scene.ch1.wake'].all, '場面への注文'); await page.click('[data-do=fine]'); await page.waitForTimeout(300); ok((await page.textContent('h2')) === 'マルタの宿', '次の場面へ進まない');
// 保存できない時は手もとに残り、開きなおすと続きから。直ると送られる
await page.evaluate(() => { window.failDb = 1; }); await page.click('.ln .ask'); await rest(); ok((await page.textContent('#state')).includes('保存できていません'), '失敗の知らせ'); await page.reload(); await page.waitForSelector('.ln'); await page.waitForTimeout(1200); ok(Object.values(await db()).filter(v => v.ask).length === 2 && (await page.textContent('#state')) === '保存ずみ', '開きなおしたあとの送りなおし ' + await page.textContent('#state'));
// 書き癖・話し方・直した行・案
await page.click('.nav [data-v=habits]'); await page.waitForSelector('#hits .ln'); ok(await page.locator('#hits .ln').count() === 60, '書き癖の一覧'); await page.fill('#f-q', 'カブ'); await page.waitForTimeout(600); ok(await page.locator('#hits .ln').count() > 4 && await page.inputValue('#f-q') === 'カブ', '言葉で探す');
await page.click('.nav [data-v=voices]'); await page.waitForSelector('#m-who-lila'); await page.fill('#m-who-lila', '語尾はのばさない'); await page.fill('#m-everything', 'ふつうに話す'); await rest(); M = await db(); ok(M['memos/who.lila']?.text && M['memos/everything']?.text, '方針の保存');
await page.evaluate(([k, v]) => window.fake.put(k, v), ['drafts/' + id(B), { text: '平気っていうのは、うそ。', why: '読点をひとつに' }]); await page.click('.nav [data-v=changes]'); await page.waitForSelector(row(B)); ok(await page.locator('.ln').count() === 4, '直した行の数 ' + await page.locator('.ln').count()); await page.click(row(B) + ' [data-do=take]'); await rest(); M = await db(); ok(M['lines/' + id(B)]?.now === '平気っていうのは、うそ。' && !M['lines/' + id(B)].ask && M['drafts/' + id(B)].done, '案を取る ' + JSON.stringify(M['lines/' + id(B)]));
// 頁の直しを、そのままソースへ
const E2 = Object.entries(M).filter(([k]) => k.startsWith('lines/')).map(([k, v]) => ({ id: k.slice(6), ...v })), W = {}, r = apply(E2.filter(e => e.now || e.cut || e.add), f => W[f] ?? readFileSync(SRC + f, 'utf8'), (f, s) => { W[f] = s; }); ok(r.done.length === 3 && !r.failed.length, '書き戻し ' + JSON.stringify(r)); const s = W['story/ch1.js'] || ''; ok(s.includes('カブって最初から白いじゃん。') && s.includes("['lila', 'ねえ?', 'neutral']") && !s.includes('今日は、風が強いよ'), 'ソースの中身');
ok(!P.errs.length, '頁のまちがい ' + P.errs.join(' / ')); await P.close();
// 保存先が無い時・スマートフォン
const Q = await openPage({ db: false, ctx: { viewport: { width: 390, height: 780 } } }); ok((await Q.page.textContent('#state')).includes('この端末に残ります'), '保存先が無い知らせ'); for (const h of ['#s-ch1-wake', '#habits', '#voices', '#changes']) { await Q.page.evaluate(x => { location.hash = x; }, h); await Q.page.waitForTimeout(200); if (h === '#s-ch1-wake') await Q.page.click('.ln .tx'); const w = await Q.page.evaluate(() => document.documentElement.scrollWidth); ok(w <= 390, `横にはみ出す ${h} ${w}`); } ok(!Q.errs.length, Q.errs.join()); await Q.close();
if (bad.length) { console.log('NG\n' + bad.join('\n')); process.exit(1); } console.log('OK 直し頁');
