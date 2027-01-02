// 新しい台本が読める形か。直し頁を実際に押して、直しが保存先に入り、台本へ書き戻せるところまで
import { readFileSync } from 'fs';
import { openPage } from './lib/scriptpage.mjs'; import { build, apply, DIR } from '../tools/script/draft.mjs'; import { check, count } from '../tools/script/style.mjs';
const bad = [], ok = (c, m) => { if (!c) bad.push(m); }, { D, bad: unread } = build(), off = check(D);
ok(!unread.length, '読めない行 ' + unread.join(' / ')); ok(!off.length, '文体の決まり(docs/style.md)\n  ' + off.join('\n  ')); ok(D.lines.every(l => /^[\w.-]+$/.test(l.id)) && new Set(D.lines.map(l => l.id)).size === D.lines.length, '行の番号'); ok(D.scenes.every(s => D.lines.some(l => l.s === s.id)), '空の場面');
// 細切れの台詞と、同じ形の二文が続く台詞を、数で見分けられるか
const c1 = count(['勝った。私だ。', '行くよ。今だ。']), c2 = count(['薬草を買ってくるから、それまで倒れないでよ。']); ok(c1.choppy === 1 && c1.two === 1 && c1.per < 6 && c2.choppy === 0 && c2.one === 1 && c2.why === 1, '数え方 ' + JSON.stringify([c1, c2]));
const [S1, S2] = D.scenes, say = D.lines.filter(l => l.s === S1.id && l.k === 'say' && !l.c && !l.t.includes('{')), [A, B, C, E] = say, pick = D.lines.find(l => l.s === S1.id && l.k === 'pick'), row = l => `.ln[data-id="${l.id}"]`, hashOf = s => '#s-' + s.id.replace(/\./g, '-');
const P = await openPage({ hash: hashOf(S1) }), { page } = P, db = () => page.evaluate(() => window.fake.all()), rest = () => page.waitForTimeout(900); let M;
ok(await page.locator('.ln').count() === D.lines.filter(l => l.s === S1.id).length, '行の数');
// 絵・動き・台詞のひと組。絵の数だけ組があり、組の並びは台本のまま
const acts = D.lines.filter((l, i) => l.s === S1.id && (l.k === 'act' || l.s !== D.lines[i - 1]?.s)).length; ok(await page.locator('.cut').count() === acts && await page.locator('.cut .shot img').count() === acts, '絵の組の数'); ok((await page.locator('.ln').evaluateAll(A => A.map(x => x.dataset.id))).join() === D.lines.filter(l => l.s === S1.id).map(l => l.id).join(), '組に分けたあとの並び');
await page.waitForFunction(() => document.querySelector('.shot img')?.naturalWidth > 0).catch(() => bad.push('絵が出ない')); ok(await page.evaluate(() => { const c = document.querySelector('.cut'), a = c.children[0].getBoundingClientRect(), b = c.children[1].getBoundingClientRect(); return b.left >= a.right; }), '広い画面で、絵と台詞が横に並ばない'); await page.click('.shot button'); ok(await page.locator('.cut.big').count() === 1, '絵が大きくならない'); await page.click('.shot button');
// 書きかえる・足す・ひとこと
await page.click(row(A) + ' .tx'); await page.fill('#ed-text', '書きかえた文。'); await page.fill('#ed-note', 'ぶっきらぼうに'); await page.click(row(A) + ' [data-do=add]'); await page.fill('#add-text-0', '足した文。'); await rest(); M = (await db())['lines/' + A.id];
ok(M?.now === '書きかえた文。' && M.was === A.t && M.note === 'ぶっきらぼうに' && M.add[0].text === '足した文。' && M.add[0].name === A.n, '書きかえの保存 ' + JSON.stringify(M)); await page.click(row(A) + ' [data-do=close]'); ok((await page.textContent(row(A) + ' ins')).includes('書きかえた文'), '直した文が見えない');
// 任せる・印・消す・戻す
await page.click(row(B) + ' .ask'); await page.click(row(C) + ' .tx'); await page.click(row(C) + ' [data-do=mark]'); await page.click(row(C) + ' [data-do=close]'); await page.click(row(E) + ' .tx'); await page.click(row(E) + ' [data-do=cut]'); await rest(); M = await db();
ok(M['lines/' + B.id]?.ask && M['lines/' + C.id]?.ask && M['lines/' + C.id].marks[0] === 'AIっぽい' && M['lines/' + E.id]?.cut, '印の保存 ' + JSON.stringify(M)); await page.click(row(C) + ' .tx'); await page.click(row(C) + ' [data-do=undo]'); await rest(); ok(!(await db())['lines/' + C.id], '元に戻しても残る');
// 注文と、よし
const sm = 'memos/scene.' + S1.id; await page.fill('#m-scene', '会話を半分に'); await page.check('#m-all'); await rest(); M = await db(); ok(M[sm]?.text === '会話を半分に' && M[sm].all, '場面への注文'); await page.click('[data-do=fine]'); await page.waitForTimeout(300); ok((await page.textContent('h2')) === S2.title, '次の場面へ進まない'); const mk2 = 'memos/scene.' + S2.id, mark = () => page.textContent(`#list a[data-s="${S2.id}"] span`); await page.click('[data-do=fine]'); await rest(); ok((await mark()) === 'よし', '「よし」の印'); await page.evaluate(k => window.fake.put(k, { ok: true }), mk2); await page.waitForTimeout(300); ok((await mark()) === '', '前の台詞に付けた「よし」が残る');
// 保存できない時は手もとに残り、開きなおすと続きから。直ると送られる
await page.evaluate(() => { window.failDb = 1; }); await page.click('.ln .ask'); await rest(); ok((await page.textContent('#state')).includes('保存できていません'), '失敗の知らせ'); await page.reload(); await page.waitForSelector('.ln'); await page.waitForTimeout(1200);
ok(Object.values(await db()).filter(v => v.ask).length === 2 && (await page.textContent('#state')) === '保存ずみ', '開きなおしたあとの送りなおし ' + await page.textContent('#state'));
// 話し方・直した行・案
await page.click('.nav [data-v=voices]'); const who = `#m-who-${A.w}`; await page.waitForSelector(who); await page.fill(who, '語尾はのばさない'); await page.fill('#m-everything', 'ふつうに話す'); await rest(); M = await db(); ok(M['memos/who.' + A.w]?.text && M['memos/everything']?.text, '方針の保存');
await page.evaluate(([k, v]) => window.fake.put(k, v), ['drafts/' + B.id, { text: '言い直した文。', why: '短く' }]); await page.click('.nav [data-v=changes]'); await page.waitForSelector(row(B)); ok(await page.locator('.ln').count() === 4, '直した行の数 ' + await page.locator('.ln').count());
await page.click(row(B) + ' [data-do=take]'); await rest(); M = await db(); ok(M['lines/' + B.id]?.now === '言い直した文。' && !M['lines/' + B.id].ask && M['drafts/' + B.id].done, '案を取る ' + JSON.stringify(M['lines/' + B.id]));
// 頁の直しを、そのまま台本へ(ファイルには書かない)
const W = {}, read = f => W[f] ?? readFileSync(DIR + f, 'utf8'), E2 = Object.entries(M).filter(([k, v]) => k.startsWith('lines/') && (v.now || v.cut || v.add)).map(([k, v]) => ({ id: k.slice(6), ...v })), r = apply(E2, read, (f, s) => { W[f] = s; }), N = build(read), L = N.D.lines.filter(l => l.s === S1.id), at = L.findIndex(l => l.t === '書きかえた文。');
ok(r.done.length === 3 && !r.failed.length && !N.bad.length, '書き戻し ' + JSON.stringify(r.failed)); ok(at >= 0 && L[at].f === A.f && L[at + 1].t === '足した文。' && L[at + 1].n === A.n && L.some(l => l.t === '言い直した文。') && !L.some(l => l.t === E.t) && N.D.lines.length === D.lines.length, '書き戻した台本');
ok(apply([{ id: A.id, was: 'ちがう文', now: 'x' }, { id: pick.id, was: pick.t, cut: true }], read, () => {}).failed.length === 2, '食いちがいを止めない');
ok(!P.errs.length, '頁のまちがい ' + P.errs.join(' / ')); await P.close();
// 保存先が無い時・スマートフォン
const Z = await openPage({ noPics: true, hash: hashOf(S1) }); await Z.page.waitForTimeout(400); ok((await Z.page.textContent('.shot')).includes('読みこめませんでした') && await Z.page.locator('.ln').count() > 5, '絵が読めない時'); await Z.close();
const Q = await openPage({ db: false, ctx: { viewport: { width: 390, height: 780 } } }); ok((await Q.page.textContent('#state')).includes('この端末に残ります'), '保存先が無い知らせ'); for (const h of [hashOf(S1), '#voices', '#changes']) { await Q.page.evaluate(x => { location.hash = x; }, h); await Q.page.waitForTimeout(250); ok(await Q.page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), '横にはみ出す ' + h); }
ok(!Q.errs.length, 'スマートフォンのまちがい ' + Q.errs.join(' / ')); await Q.close();
if (bad.length) { console.log('NG\n' + bad.join('\n')); process.exit(1); } console.log('OK 直し頁');
