// 撮った絵を、直し頁が読む形にまとめる:  node tools/script/shots/join.mjs <絵のフォルダ> <出す先>
// 出す先に shots.json(絵のある行のid)と shots/<場面>.json(行のid → 絵の中身)を置く。絵のない場面、台本とずれた絵、長く続きすぎる組を知らせる
import { readFileSync, writeFileSync, existsSync, mkdirSync } from 'node:fs';
import { join } from 'node:path';
import { build } from '../draft.mjs';
const [dir, out] = process.argv.slice(2), { D } = build(), M = [], bad = [], far = []; if (!out) { console.log('join.mjs <絵のフォルダ> <出す先>'); process.exit(1); } mkdirSync(join(out, 'shots'), { recursive: true });
for (const s of D.scenes) {
  const f = join(dir, s.id + '.json'); if (!existsSync(f)) { bad.push(`${s.id} ${s.title}: 絵がない`); continue; } const m = JSON.parse(readFileSync(f)), L = D.lines.filter(l => l.s === s.id); M.push(...Object.keys(m));
  for (const id in m) { if (!L.some(l => l.id === id)) bad.push(`${s.id} ${m[id]}: 行が台本にない`); if (!existsSync(join(dir, m[id]))) bad.push(`${m[id]}: ファイルがない`); } if (!m[L[0].id]) bad.push(`${s.id}: 始まりの絵がない`);
  writeFileSync(join(out, 'shots', s.id + '.json'), JSON.stringify(Object.fromEntries(Object.entries(m).filter(([, f]) => existsSync(join(dir, f))).map(([id, f]) => [id, readFileSync(join(dir, f)).toString('base64')]))));
  let n = 0, top = L[0]; for (const l of [...L, null]) { if (!l || m[l.id]) { if (n > 9) far.push(`${s.id} ${n}行 ${top.t.slice(0, 24)}`); n = 0; top = l; } n++; }
}
writeFileSync(join(out, 'shots.json'), JSON.stringify(M)); console.log(M.length + '枚', bad.length ? '\nNG\n' + bad.join('\n') : 'ずれなし', far.length ? '\n長い組\n' + far.join('\n') : ''); process.exit(bad.length ? 1 : 0);
