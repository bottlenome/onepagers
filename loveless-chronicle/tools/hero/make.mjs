// 人の顔を回して見るページを作る: node tools/hero/make.mjs 出力先 [並べたい絵のフォルダ(list.json と絵)]
import { build } from 'esbuild'; import { cpSync, mkdirSync, writeFileSync } from 'node:fs'; import { dirname, join } from 'node:path'; import { fileURLToPath } from 'node:url';
const here = dirname(fileURLToPath(import.meta.url)), root = join(here, '../..'), [out, more] = process.argv.slice(2); if (!out) throw new Error('出力先がありません'); mkdirSync(join(out, 'e'), { recursive: true });
const { partsOf } = await import('../../src/anim/person.js'), { PEOPLE } = await import('./view.js'), need = new Set(PEOPLE.flatMap(p => partsOf(p[2]())));
for (const f of ['people/people.json', 'people/more.json', 'weapons.bin', 'props.bin', ...[...need].map(n => 'people/' + n + '.bin')]) try { cpSync(join(root, 'assets/models', f), join(out, 'models', f)); } catch (e) { if (e.code !== 'ENOENT') throw e; }          // 使わない名前(faceなし等)は、ファイルがない
for (const f of ['front', 'quarter', 'side', 'back', 'smile', 'angry', 'surprise', 'pain']) cpSync(join(root, 'docs/chara/hero-m2/b', f + '.webp'), join(out, 'e', f + '.webp'));
writeFileSync(join(out, 'e/list.json'), '[]'); if (more) cpSync(more, join(out, 'e'), { recursive: true });
cpSync(join(here, 'view.html'), join(out, 'index.html')); await build({ entryPoints: [join(here, 'view.js')], bundle: true, minify: true, format: 'iife', outfile: join(out, 'app.js'), loader: { '.css': 'text' }, logLevel: 'error' });
