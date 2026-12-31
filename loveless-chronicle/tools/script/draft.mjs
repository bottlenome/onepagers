// 新しい台本(docs/script/*.md)と、直し頁(tools/script/page)の橋わたし
//   node tools/script/draft.mjs build <出す先.json>        頁が読む script.json にする
//   node tools/script/draft.mjs apply <直し.json> [--dry]  頁で直した分を、台本へ書き戻す
// 台本の書き方: 「# 章」「## 場面の題 | 場所」「名前(表情): 台詞」「* 動き」「> 選ぶ言葉」。字下げした行は、すぐ上の選ぶ言葉への返事
// 直しの一件: { id, was: 元の文, now?: 直した文, cut?: 消す, add?: [{ name, text }] この後に足す }
import { readFileSync, writeFileSync, readdirSync } from 'fs';
import { fileURLToPath } from 'url';

export const DIR = fileURLToPath(new URL('../../docs/script/', import.meta.url)), LONG = 48;
const hash = s => { let a = 2166136261, b = 5381; for (const c of s) { const n = c.codePointAt(0); a = Math.imul(a ^ n, 16777619) >>> 0; b = (Math.imul(b, 33) + n) >>> 0; } return (a.toString(36) + b.toString(36)).slice(0, 9); };
const chapters = () => readdirSync(DIR).filter(f => /^\d+\.md$/.test(f)).sort((a, b) => parseInt(a) - parseInt(b)), disk = f => readFileSync(DIR + f, 'utf8');

export function build(read = disk) {
  const D = { groups: [], scenes: [], lines: [] }, src = new Map(), seen = new Map(), long = [], bad = [];
  for (const f of chapters()) {
    const g = 'n' + parseInt(f); let s = null, pick = '';
    read(f).split('\n').forEach((raw, i) => {
      const t = raw.trim(), sub = /^\s/.test(raw); let m, l; if (!t) return;
      if ((m = t.match(/^# (.+)$/))) return D.groups.push({ id: g, title: m[1] });
      if ((m = t.match(/^## (.+?) \| (.+)$/))) { s = `${g}.${D.scenes.filter(x => x.group === g).length + 1}`; pick = ''; return D.scenes.push({ id: s, group: g, title: m[1], at: m[2] }); }
      if ((m = t.match(/^\* (.+)$/))) l = { k: 'act', w: '', n: '', t: m[1] };
      else if ((m = t.match(/^> (.+)$/))) l = { k: 'pick', w: 'hero', n: '主人公', t: m[1] };
      else if ((m = t.match(/^([^:(]+?)(?:\((.+?)\))?: (.+)$/))) l = { k: 'say', w: 'p-' + hash(m[1]), n: m[1], t: m[3], ...(m[2] ? { f: m[2] } : {}) };
      if (!l || !s || (sub && (!pick || l.k === 'pick'))) return bad.push(`${f}:${i + 1} ${t}`);
      if (sub) l.c = `${pick}を選んだとき`; else pick = l.k === 'pick' ? l.t : '';
      let id = `${s}-${hash(l.n + l.t)}`; const k = seen.get(id) || 0; seen.set(id, k + 1); if (k) id += '-' + k;
      if (l.k !== 'act' && [...l.t.replace(/\{[^{}]+\}/g, '名前名前')].length > LONG) long.push(`${f}:${i + 1} ${l.t}`);
      D.lines.push({ id, s, ...l }); src.set(id, { f, i, head: raw.slice(0, raw.length - raw.trimStart().length + t.length - l.t.length), l });
    });
  }
  return { D, src, long, bad };
}

export function apply(edits, read = disk, write = (f, s) => writeFileSync(DIR + f, s)) {
  const { src } = build(read), T = {}, done = [], failed = [], no = (e, why) => failed.push({ ...e, why });
  for (const e of edits) {
    const x = src.get(e.id); if (!x || x.l.t !== e.was) { no(e, '元の文が、今の台本にない'); continue; }
    if (x.l.k === 'pick' && (e.cut || e.add?.length)) { no(e, '選ぶ言葉は、返事ごと手で直す'); continue; }
    const R = (T[x.f] ??= read(x.f).split('\n').map(s => [s])), pad = x.head.match(/^\s*/)[0];
    if (e.cut) R[x.i][0] = null; else if (e.now) R[x.i][0] = x.head + e.now.trim();
    for (const a of e.add || []) if (a.text?.trim()) R[x.i].push(pad + (a.name ? a.name + ': ' : '* ') + a.text.trim());
    done.push(e.id);
  }
  for (const f in T) write(f, T[f].flat().filter(s => s !== null).join('\n'));
  return { done, failed };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [, , cmd, path, dry] = process.argv;
  if (cmd === 'build' && path) {
    const { D, long, bad } = build(); if (bad.length) { console.error('読めない行:\n' + bad.join('\n')); process.exit(1); }
    writeFileSync(path, JSON.stringify(D)); if (long.length) console.log(`窓に入りきらないかもしれない行(${LONG}字より長い):\n` + long.join('\n')); console.log(`${D.scenes.length} 場面 ${D.lines.length} 行 → ${path}`);
  } else if (cmd === 'apply' && path) {
    const E = JSON.parse(readFileSync(path, 'utf8')), r = apply(Array.isArray(E) ? E : Object.values(E), undefined, dry ? () => {} : undefined);
    console.log(`${r.done.length} 件を書き戻した${dry ? '(ためし)' : ''}`); for (const f of r.failed) console.log(`手で: ${f.id} ${f.why}\n   ${f.was}${f.now ? '\n → ' + f.now : ''}`);
  } else console.log('build <出す先.json> | apply <直し.json> [--dry]');
}
