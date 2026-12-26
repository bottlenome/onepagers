// 台詞の抜き出しと書き戻し(tools/script/script.mjs)が、ソースを壊さずに往復できるか
import { readFileSync } from 'fs';
import { parse } from 'acorn';
import { extract, apply, literal, pageJson, SRC } from '../tools/script/script.mjs';
const bad = [], ok = (c, m) => { if (!c) bad.push(m); }, disk = f => readFileSync(SRC + f, 'utf8');
const D = extract(), by = Object.fromEntries(D.lines.map(l => [l.id, l])); ok(new Set(D.lines.map(l => l.id)).size === D.lines.length, 'id が重なっている'); ok(D.lines.length > 1400, '拾えた文が少ない ' + D.lines.length);
ok(D.lines.every(l => /^[\w.-]+$/.test(l.id)), 'id に使えない字'); ok(D.lines.every(l => l.kind !== 'say' || l.name), '話し手のない台詞 ' + D.lines.filter(l => l.kind === 'say' && !l.name).map(l => l.id)); JSON.parse(pageJson(D));
// 紙の上のソース。書いた先を、次の読みに使う
const paper = () => { const M = {}; return { M, read: f => M[f] ?? disk(f), write: (f, s) => { M[f] = s; } }; };
// 全部の文を書きかえ、読みなおし、元へ戻す
{ const p = paper(), all = D.lines.map(l => ({ id: l.id, was: l.text, now: `'${l.text}\\` + '`$' })), r = apply(all, p.read, p.write); ok(!r.failed.length, '書き戻せない文 ' + JSON.stringify(r.failed.slice(0, 3)));
  const E = extract(p.read); ok(E.lines.length === D.lines.length, `文の数が変わった ${D.lines.length}→${E.lines.length}`); const count = L => { const m = new Map(); for (const l of L) m.set(l, (m.get(l) || 0) + 1); return m; }, a = count(D.lines.map(l => `${l.scene}|${l.who}|${l.kind}|${/^\s*/.exec(l.text)[0]}'${l.text}\\` + '`$' + /\s*$/.exec(l.text)[0])), b = count(E.lines.map(l => `${l.scene}|${l.who}|${l.kind}|${l.text}`)); let miss = 0; for (const [k, n] of a) if (b.get(k) !== n) { if (miss++ < 3) bad.push('書いた通りに読めない ' + k); }
  const back = apply(E.lines.map((l, i) => ({ id: l.id, was: l.text, now: D.lines[i].text })), p.read, p.write); ok(!back.failed.length, '戻せない文 ' + back.failed.length); const F = extract(p.read); const d = F.lines.find((l, i) => l.text !== D.lines[i]?.text || l.id !== D.lines[i].id); ok(!d, '元に戻らない ' + JSON.stringify([d?.id, d?.text, D.lines[F.lines.indexOf(d)]?.id, D.lines[F.lines.indexOf(d)]?.text])); }
// 差しこみ・足す・消す・食いちがい
{ const p = paper(), t = D.lines.find(l => l.vars && Object.keys(l.vars).includes('主人公') && l.scene === 'ch1.inn'), a = D.lines.find(l => l.text === 'カブはもともと白いのにね。'), c = D.lines.find(l => l.text === '畑のハンスさんがね、カブが白くなったって騒いでたの。'), solo = D.lines.find(l => l.text === '…おかえりなさい。');
  const r = apply([{ id: t.id, was: t.text, now: 'やあ、{主人公}。' }, { id: a.id, was: a.text, now: 'カブは{主人公}より白い。', add: [{ who: 'lila', text: 'ね。' }, { who: '', text: '風が吹く。' }] }, { id: c.id, was: c.text, cut: true }, { id: solo.id, was: solo.text, cut: true }, { id: 'nai-1', was: 'ない', now: 'x' }, { id: D.lines[9].id, was: '別の文', now: 'x' }, { id: D.lines.find(l => l.vars && l.id !== t.id && l.scene === 'ch1.wake').id, now: '{だれか}' }], p.read, p.write);
  ok(r.done.length === 3 && r.failed.length === 4, `受けた数 ${r.done.length} 断った数 ${r.failed.length} ${JSON.stringify(r.failed)}`); const s = p.M['story/ch1.js']; ok(s.includes('`やあ、${S.st.p.name}。`'), '名の差しこみ'); ok(s.includes("['lila', `カブは${S.st.p.name}より白い。`, 'joy'], ['lila', 'ね。', 'neutral'], '風が吹く。'"), '足した行'); ok(!s.includes('騒いでた') && s.includes("'smile'], ['lila', `カブは"), '消した行'); parse(s, { ecmaVersion: 'latest', sourceType: 'module' }); }
if (bad.length) { console.log('NG\n' + bad.join('\n')); process.exit(1); } console.log(`OK 台詞の往復 ${D.scenes.length}場面 ${D.lines.length}文`);
