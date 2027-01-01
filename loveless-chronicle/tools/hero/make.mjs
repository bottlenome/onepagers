// 頭を回して見るページを作る: node make.mjs 出力先 [python] [並べたい絵のフォルダ(list.json と絵)]
import { buildSync } from 'esbuild'; import { execFileSync } from 'node:child_process'; import { cpSync, mkdirSync, writeFileSync } from 'node:fs'; import { dirname, join } from 'node:path'; import { fileURLToPath } from 'node:url';
const here = dirname(fileURLToPath(import.meta.url)), root = join(here, '../..'), [out, py = 'python3', more] = process.argv.slice(2); if (!out) throw new Error('出力先がありません');
mkdirSync(join(out, 'models/people'), { recursive: true }); mkdirSync(join(out, 'e'), { recursive: true });
execFileSync(py, [join(here, 'build.py'), out], { stdio: 'inherit' });
for (const f of ['people/people.json', 'people/more.json', 'people/wear_warrior_A.bin', 'weapons.bin', 'props.bin']) cpSync(join(root, 'assets/models', f), join(out, 'models', f));
for (const f of ['front', 'quarter', 'side', 'back', 'smile', 'angry', 'surprise', 'pain']) cpSync(join(root, 'docs/chara/hero-m2/b', f + '.webp'), join(out, 'e', f + '.webp'));
writeFileSync(join(out, 'e/list.json'), '[]'); if (more) cpSync(more, join(out, 'e'), { recursive: true });
cpSync(join(here, 'view.html'), join(out, 'index.html')); buildSync({ entryPoints: [join(here, 'view.js')], bundle: true, format: 'iife', outfile: join(out, 'app.js'), loader: { '.css': 'text' }, logLevel: 'error' });
