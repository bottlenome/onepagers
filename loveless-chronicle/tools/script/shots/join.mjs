// 撮った絵の表をひとつにまとめる:  node tools/script/shots/join.mjs <絵のフォルダ>
// 場面ごとの <場面>.json を shots.json(行のid → ファイル名)にし、絵のない場面、台本とずれた絵、長く続きすぎる組を知らせる
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import { build } from '../draft.mjs';
const dir = process.argv[2], { D } = build(), M = {}, bad = [], far = [];
for (const s of D.scenes) {
  const f = join(dir, s.id + '.json'); if (!existsSync(f)) { bad.push(`${s.id} ${s.title}: 絵がない`); continue; } const m = JSON.parse(readFileSync(f)), L = D.lines.filter(l => l.s === s.id); Object.assign(M, m);
  for (const id in m) { if (!L.some(l => l.id === id)) bad.push(`${s.id} ${m[id]}: 行が台本にない`); if (!existsSync(join(dir, m[id]))) bad.push(`${m[id]}: ファイルがない`); } if (!m[L[0].id]) bad.push(`${s.id}: 始まりの絵がない`);
  let n = 0, top = L[0]; for (const l of [...L, null]) { if (!l || m[l.id]) { if (n > 9) far.push(`${s.id} ${n}行 ${top.t.slice(0, 24)}`); n = 0; top = l; } n++; }
}
writeFileSync(join(dir, 'shots.json'), JSON.stringify(M)); console.log(Object.keys(M).length + '枚', bad.length ? '\nNG\n' + bad.join('\n') : 'ずれなし', far.length ? '\n長い組\n' + far.join('\n') : ''); process.exit(bad.length ? 1 : 0);
