// 台詞の抜き出しと書き戻し。直し頁(tools/script/page)と、ソースの橋わたし
//   node tools/script/script.mjs extract <出す先.json>        ソースから、場面と話し手つきで抜き出す
//   node tools/script/script.mjs apply <直し.json> [--dry]    頁で直した分を、元の場所へ書き戻す
// 直しの一件: { id, was: 元の文, now?: 直した文, cut?: 消す, add?: [{ who, text }] この後に足す }
// 書き戻せるのは、元の文が今のソースと同じときだけ。食いちがった分は、書かずに知らせる
import { readFileSync, writeFileSync, readdirSync } from 'fs';
import { fileURLToPath } from 'url';
import { parse } from 'acorn';
import { CAST } from '../../src/data/cast.js';
import { STEPS } from '../../src/story/steps.js';
import { PLACE } from '../../src/story/talk.js';
import { QUESTS } from '../../src/story/quests.js';
import { BOSSES } from '../../src/data/tables.js';

export const SRC = fileURLToPath(new URL('../../src/', import.meta.url));
const JP = /[ぁ-んァ-ヶ一-龠々〇]/, SENT = /[。!?…]/;

// ---- 章と場面の見出し ----
const GROUPS = [['c0', '序章'], ['c1', '第一章 始まりの町'], ['c2', '第二章 港町'], ['c3', '第三章 竜の鉱山'], ['c4', '第四章 迷いの森'], ['c5', '第五章 古城の約束'], ['c6', '第六章 終頁の塔'], ['c7', '終章 手'], ['c8', '隠し章 また明日'], ['quest', '依頼'], ['talk', '町の人'], ['road', '道中と本'], ['text', '説明と画面の文']];
const SCENES = {
  c0: { 'pro.open': '竜との戦い', 'pro.white': '白くなる' },
  c1: { 'ch1.wake': '丘の石像が目をさます', 'ch1.inn': 'マルタの宿', 'ch1.guild': 'ギルドで登録', 'ch1.report': 'カルラに報告', 'ch1.yona': '転職場のヨナ', 'ch1.field': '白くなった畑', 'ch1.fieldAfter': '畑の戦いのあと', 'ch1.mayor': '町長の手紙', 'ch1.night': '旅立ちの前の夜' },
  c2: { 'ch2.camp': '隊商の休み場', 'ch2.campAfter': '盗賊の頭をたおしたあと', 'ch2.port': '港町につく', 'ch2.irma': '転職官イルマ', 'ch2.lantern': '灯流しの夜' },
  c3: { 'ch3.gate': '山道の関守', 'ch3.gateAfter': '関守をたおしたあと', 'ch3.gateLost': '関守に負けたとき', 'ch3.town': '鉱山の町', 'ch3.miner': '鉱夫頭の話', 'ch3.enter': '鉱山へ入る', 'ch3.deep': '鉱山の底', 'ch3.dragon': '竜との対面', 'ch3.dragonLost': '竜に負けたとき', 'ch3.dragonAfter': '竜をたおしたあと', 'ch3.doll': '人形' },
  c4: { 'ch4.castle': '城下町につく', 'ch4.king': '王との話', 'ch4.ambush': '森の弓', 'ch4.village': 'エルフの里', 'ch4.laurel': '根の玉座', 'ch4.laurelAfter': 'ラウレル王のあと', 'ch4.leave': '里を出る' },
  c5: { 'ch5.last': '最後の街', 'ch5.gate': '古城の門', 'ch5.library': '図書室の肖像', 'ch5.heath': '円卓の間のヒース', 'ch5.heathAfter': 'ヒースのあと', 'ch5.night': 'わたし、たぶん、人じゃない' },
  c6: { 'ch6.gate': '塔の入口', 'ch6.m1': '一つめの思い出', 'ch6.m2': '二つめの思い出', 'ch6.m3': '三つめの思い出', 'ch6.m4': '四つめの思い出', 'ch6.m5': '五つめの思い出', 'ch6.top': '頂上の魔神', 'ch6.crack': '面が割れる', 'ch6.words': '言葉が消え、書き戻される', 'ch6.sion': 'シオンを止める' },
  c7: { 'fin.page': '最後の頁', 'fin.world': '色が戻る世界', 'fin.home': '三年後の丘' },
  c8: { 'deep.open': '古城の扉がひらく', 'deep.enter': '奥へ', 'deep.four': '四人の英雄', 'deep.bye': '四人との別れ' },
  road: { 'ch2.brave': '勇者になる', memory: 'リラの、思い出の問い', lost: '転職で忘れること', bark: '戦いと旅のひとこと', why: '負けたときのリラ', heath: 'ヒースの十の誓約', event: '道中のできごと', recap: 'リラの年代記(あらすじ)', goal: '次の行き先' },
  text: { tip: '遊び方の手引き', boss: 'ボスの叫び', arena: '闘技場の十五人', cat: '町の猫', job: '職業と作戦', skill: '技の説明', item: '道具と武具の説明', shop: '店と施設', menu: 'メニュー', talkui: '戦いの前後と記録', title: 'はじめの画面', etc: 'そのほか' },
};
const TOWN = { town1: '始まりの町', porttown: '港町', castle: '城下町', minetown: '鉱山の町', elfvillage: 'エルフの里', lasttown: '最後の街', farm: '畑' };
const FACE = { soft: 'やわらかく', smile: '笑顔', worry: '困り顔', sad: '悲しげ', serious: '真剣', cry: '涙', surprise: '驚く', joy: 'うれしそう', shy: '照れる', pain: '苦しげ', laugh: '笑う', closed: '目を閉じて', empty: 'うつろ', shout: '叫ぶ', angry: '怒る', tired: '疲れて' };
const STEP = Object.fromEntries(STEPS.map(s => [s.id, s])), CH = '一二三四五六七', atStep = id => id === 'end' ? '結末のあと' : STEP[id] ? `第${CH[STEP[id].ch - 1] || ''}章${STEP[id].obj ? '「' + STEP[id].obj + '」' : ''}から` : '';
// 場面の中に出てくるが、台詞ではない言葉(画面から消える欄の名など)
const SKIP = { 'ch6.words': new Set(['道具', '技の名', '仲間の名', '体力', '名前', 'オート']) };
const FILES = ['story/ch6.js', 'story/ch1.js', 'story/ch2.js', 'story/ch4.js', 'story/quests.js', 'story/talk.js', 'story/memory.js', 'story/why.js', 'story/director.js', 'story/recap.js', 'story/steps.js', 'data/arena.js', 'data/bosses.js', 'data/critters.js', 'data/tables.js', 'data/skills.js', 'game/hero.js', 'ui/shops.js', 'ui/menu.js', 'ui/talk.js', 'ui/title.js', 'ui/ui.js'];
const OF = { 'data/arena.js': 'arena', 'data/bosses.js': 'boss', 'data/critters.js': 'cat', 'data/skills.js': 'skill', 'ui/shops.js': 'shop', 'ui/menu.js': 'menu', 'ui/talk.js': 'talkui', 'ui/title.js': 'title', 'ui/ui.js': 'etc', 'game/hero.js': 'etc' };

const hash = s => { let a = 2166136261, b = 5381; for (const c of s) { const n = c.codePointAt(0); a = Math.imul(a ^ n, 16777619) >>> 0; b = (Math.imul(b, 33) + n) >>> 0; } return (a.toString(36) + b.toString(36)).slice(0, 9); };
const str = n => n?.type === 'Literal' && typeof n.value === 'string' ? n.value : null, key = n => n.key?.name ?? n.key?.value;
const prop = (o, k) => o?.type === 'ObjectExpression' ? o.properties.find(p => key(p) === k)?.value : null;
const NAME = { guardA: '門番', guardB: '門番', guardC: '門番', guardD: '門番' }, chose = t => `「${/^「[^」]*」$/.test(t) ? t.slice(1, -1) : t}」を選んだとき`;
const VAR = [[/(^|\.)p\.name$/, '主人公'], [/jobName/, '職業'], [/^O\.name$/, '古い名']];

// 一つのファイルから、文を位置つきで拾う
function scan(file, src) {
  const tree = parse(src, { ecmaVersion: 'latest', sourceType: 'module', onComment: [] }), out = [], up = [], picks = [];
  const has = f => up.some(f), callee = n => n.callee.type === 'MemberExpression' ? n.callee.property.name : n.callee.name;
  const visit = (n, P) => {
    if (!n || typeof n !== 'object') return;
    if (Array.isArray(n)) { for (const x of n) visit(x); return; }
    if (n.type === 'CallExpression' && callee(n) === 'choose' && n.arguments[0]?.type === 'ArrayExpression') { const d = up.at(-1)?.type === 'AwaitExpression' ? up.at(-2) : up.at(-1); if (d?.type === 'VariableDeclarator') picks.push([d.id.name, n.start, n.arguments[0].elements.map(str)]); }
    let text = str(n), vars = null, raw = false;
    if (n.type === 'TemplateLiteral') { vars = {}; let i = 0; text = n.quasis.map((q, j) => { const e = n.expressions[j]; if (!e) return q.value.cooked; const s = src.slice(e.start, e.end); let w = VAR.find(v => v[0].test(s))?.[1] || '語' + (++i); vars[w] = s; return q.value.cooked + `{${w}}`; }).join(''); raw = n.quasis.some(q => /<\/?[a-z]/.test(q.value.cooked)); }
    if (text != null && /[ぁ-んァ-ヶ一-龠々〇。]/.test(text.replace(/\{[^{}]*\}/g, '')) && !raw && !/<\/?[a-z]/.test(text)) { const c = context(n, up, text, file, src, picks, callee); if (c) out.push({ ...c, text, vars, start: n.start, end: n.end, tpl: n.type === 'TemplateLiteral' }); }
    up.push(n); for (const k in n) if (k !== 'type' && k !== 'start' && k !== 'end' && k !== 'loc') visit(n[k]); up.pop();
  };
  visit(tree); return out;
}

// その文が、どの場面の、だれの、どんな時の言葉か
function context(n, up, text, file, src, picks, callee) {
  const C = { who: '', name: '', kind: 'say', face: '', when: '' }, inChapter = /story\/ch\d/.test(file); let scene = null, top = null, list = null;
  const pos = up.length - 1, at = i => up[pos - i], par = at(0);
  if ((par.type === 'Property' && par.key === n) || par.type === 'AssignmentPattern') return null;
  if (par.type === 'BinaryExpression' && /^[!=]==?$/.test(par.operator)) return null;
  if (par.type === 'CallExpression' && callee(par) === 'replace') return null;
  if (par.type === 'Property' && ['name', 'ja', 'title', 'pop'].includes(key(par)) && !SENT.test(text)) return null;
  for (let i = pos; i >= 0; i--) { const x = up[i], y = up[i - 1]; if (x.type === 'VariableDeclarator' && up[i - 2]?.type === 'ExportNamedDeclaration') top = x.id.name; if (x.type === 'FunctionDeclaration') top ||= x.id.name; if (x.type === 'MethodDefinition') top = key(x); }
  if (inChapter) { const f = up.find((x, i) => x.type === 'Property' && x.method && up[i - 1]?.type === 'ObjectExpression' && up[i - 2]?.type === 'VariableDeclarator'); if (!f || !top) return null; scene = top + '.' + key(f); if (SKIP[scene]?.has(text)) return null; }

  // 話し手。['lila', '…'] の形、S.say('lila', …)、tell、choose
  let child = n;
  for (let i = 0; i <= pos; i++) {
    const x = at(i);
    if (x.type === 'ArrayExpression') {
      const j = x.elements.indexOf(child), w = str(x.elements[0]);
      if (!C.who && !C.tag && j === 1 && w != null && /^\w*$/.test(w) && (inChapter || file === 'story/quests.js')) { if (at(i + 1)?.type === 'Property' && !CAST[w]) C.name = w; else C.who = w; const f = x.elements[2], o = f?.type === 'ObjectExpression' ? f : null; C.face = str(f) || str(prop(o, 'face')) || ''; C.name ||= str(prop(o, 'name')) || ''; C.tag = 1; if (at(i + 1)?.type === 'ArrayExpression') list ||= { arr: at(i + 1), el: x, form: 'who' }; }
      else if (!C.tag && inChapter && j === 1 && w && JP.test(w) && w.length < 7 && ['ArrayExpression', 'Property'].includes(at(i + 1)?.type)) { C.name = w; C.tag = 1; if (child === n && str(x.elements[1]) == null) C.tag = 0; }
      else if (inChapter && j === 0 && child === n && x.elements.length >= 2 && at(i + 1) && text.length < 7 && !SENT.test(text) && at(i + 1).type !== 'CallExpression' && !(at(i + 1).type === 'MemberExpression')) return null;
    }
    if (x.type === 'MemberExpression' && x.computed && x.object === child && child.type === 'ArrayExpression' && !C.when) { const k = src.slice(x.property.start, x.property.end), e = n === child ? -1 : child.elements.findIndex(q => q && q.start <= n.start && q.end >= n.end), o = picks.filter(p => p[0] === k).at(-1); if (e >= 0) C.when = o?.[2][e] ? chose(o[2][e]) : ''; }
    if ((x.type === 'IfStatement' || x.type === 'ConditionalExpression') && x.test !== child && !C.when) {
      const yes = x.consequent === child, t = src.slice(x.test.start, x.test.end), m = /^(\w+) === (\d+)$/.exec(t), o = v => picks.filter(p => p[0] === v).at(-1)?.[2], q = (v, k) => o(v)?.[k] ? chose(o(v)[k]) : '';
      if (m && yes) C.when = q(m[1], +m[2]); else if (m && o(m[1])) { const L = o(m[1]); C.when = q(m[1], Math.min(L.length - 1, +m[2] + 1)); } else if (/^!?\w+$/.test(t) && o(t.replace('!', ''))) C.when = q(t.replace('!', ''), yes === (t[0] === '!') ? 0 : 1); else if (inChapter) C.when = '場合による';
    }
    if (x.type === 'CallExpression') {
      const f = callee(x), a = x.arguments;
      if (!C.tag && f === 'say') { if (a.indexOf(child) === 1) { C.who = str(a[0]) ?? ''; const o = a[2]; C.name = str(prop(o, 'name')) || ''; C.face = str(prop(o, 'face')) || ''; C.tag = 1; } }
      else if (!C.tag && f === 'tell') { C.kind = 'tell'; C.tag = 1; }
      else if (!C.tag && f === 'lines' && inChapter && child.type === 'ArrayExpression' && child.elements.includes(n)) { C.kind = 'tell'; C.tag = 1; list ||= { arr: child, el: n, form: 'text' }; }
      else if (!C.tag && (f === 'choose' || f === 'heroSays')) { C.kind = 'pick'; C.who = 'hero'; C.tag = 1; }
      else if (!C.tag && f === 'card') { C.kind = 'card'; C.tag = 1; }
      else if (!C.tag && f === 'poem') { C.kind = 'tell'; C.tag = 1; }
      else if (!C.tag && f === 'cut') { C.who = str(a[3]) ?? ''; if (!C.who) C.kind = 'tell'; C.tag = 1; }
      else if (inChapter && !C.tag && ['bring', 'key', 'title', 'boss', 'eraseWord', 'warp', 'inkName'].includes(f)) return null;
      else if (!C.tag && f === 'toast') { C.kind = 'ui'; C.tag = 1; }
    }
    child = x;
  }
  const path = up.filter(x => x.type === 'Property').map(key), arrs = up.filter(x => x.type === 'ArrayExpression'), inProp = k => path.includes(k);
  const label = () => { for (let i = 0; i <= pos; i++) { const x = at(i); if (x.type === 'ObjectExpression') { const v = str(prop(x, 'name')); if (v && v !== text) return v; } if (x.type === 'ArrayExpression' || x.type === 'CallExpression') { const L = (x.elements || x.arguments).map(str).filter(v => v && JP.test(v)); if (L.length && L[0] !== text && L[0].length < 14) return L[0]; } } return ''; };

  if (!inChapter) switch (file) {
    case 'story/quests.js': { if (top !== 'QUESTS') return null; const q = path[0]; scene = 'quest.' + q; C.when = inProp('ask') ? '頼まれるとき' : inProp('done') ? '終わったとき' : inProp('after') ? '終わったあと' : inProp('steps') ? '途中' : ''; if (!C.tag) { C.kind = 'ui'; C.name = path.at(-1) === 'obj' ? 'すること' : path.at(-1) === 'after' ? '記録' : path.at(-1) === 'word' ? '見つけたとき' : ''; } break; }
    case 'story/talk.js': {
      if (top === 'TALK') { C.who = path[0]; scene = 'talk.' + path[0]; const s = arrs.at(-1); C.when = atStep(str(s.elements[0])); list = { arr: s, el: n, form: 'text', min: 2 }; }
      else if (top === 'CHAT') { const t = path[0], F = (PLACE[t] || []).filter(o => /^npc/.test(o.at)), i = arrs.at(-2).elements.indexOf(arrs.at(-1)); scene = 'chat.' + t; C.name = F.find(o => o.at === 'npc' + (i + 1))?.name || '町の人'; C.when = arrs.at(-1).elements.indexOf(n) ? '結末のあと' : 'ふだん'; }
      else if (top === 'BARKS') { scene = 'bark'; C.who = path[0]; C.when = { start: '戦いのはじめ', perfect: '見切ったとき', res: '共鳴したとき', ult: '必殺', low: '主人公があぶないとき', revive: '助け起こすとき', win: '勝ったとき', level: 'レベルが上がったとき', brk: '敵の体勢が崩れたとき', heal: '癒やすとき', rain: '雨', taunt: '敵を引きつけるとき', mark: '狙いを定めるとき', cat: '猫をなでたとき', bow: '虹', night: '夜', idle: '歩いているとき', flower: '花を見つけたとき', far: 'はなれたとき', down: '倒れたとき' }[path[1]] || path[1]; }
      else if (top === 'RUMOR') { scene = 'chat.rumor'; C.name = '酒場のうわさ'; C.when = atStep(str(arrs.at(-1).elements[0])); }
      else return null; break; }
    case 'story/memory.js': { if (top === 'LOST') { scene = 'lost'; C.kind = 'ui'; C.name = '忘れること'; } else { scene = 'memory'; const k = path.at(-1); if (k === 'q' || k === 'ok') { C.who = 'lila'; C.when = k === 'q' ? '問い' : '正しく答えたとき'; } else { C.kind = 'pick'; C.who = 'hero'; C.when = k === 'a' ? '正しい答え' : k === 'x' ? 'ちがう答え' : '選んだ事による答え'; } C.unit = str(prop(up.filter(x => x.type === 'ObjectExpression').at(-1), 'id')); } break; }
    case 'story/why.js': scene = 'why'; C.who = 'lila'; break;
    case 'story/recap.js': scene = 'recap'; C.who = 'lila'; C.when = path[0] ? atStep(path[0]).replace(/から$/, '') : ''; break;
    case 'story/steps.js': { const k = path.at(-1); if (top === 'STEPS') { if (k !== 'obj' && k !== 'press') return null; scene = 'goal'; C.kind = 'ui'; C.name = k === 'obj' ? '次の行き先' : 'ボタン'; } else if (top === 'TIPS') { scene = 'tip'; C.kind = 'ui'; C.name = label(); } else return null; break; }
    case 'story/director.js': if ((!SENT.test(text) && text.length < 9) || /^[。 ]|^[〇零一二三四五六七八九]+$/.test(text)) return null; scene = C.who === 'heath' || /誓約|[てで]はならない/.test(text) ? 'heath' : 'event'; if (scene === 'heath') C.who = 'heath'; else if (!C.who) C.kind = 'ui'; break;
    default: {
      if (!SENT.test(text) && text.length <= 16) return null; if (/^[。、・ が]|px|Open Font/.test(text)) return null; C.kind = 'ui'; C.name = label(); scene = OF[file];
      if (file === 'data/tables.js') { if (['AREAS', 'SHOPS'].includes(top)) return null; scene = ['JOBS', 'STRATS', 'RES'].includes(top) ? 'job' : top === 'ARENA' ? 'arena' : 'item'; }
      if (file === 'data/bosses.js') { C.kind = 'say'; C.name = BOSSES[path[0]]?.name || ''; }
      if (file === 'data/arena.js' || (top === 'ARENA' && path.at(-1) === 'say')) { C.kind = 'say'; C.name ||= '闘技場の相手'; } else if (top === 'ARENA' && path.at(-1) === 'hint') C.when = '戦う前の見立て';
    }
  }
  if (!scene) return null;
  if (inChapter && !C.tag) { if (scene === 'ch6.m3' && par.type === 'ArrayExpression') C.who = ['sion_young', 'lila0'][par.elements.indexOf(n)]; else return null; }
  if (inChapter && C.kind === 'say' && !C.who && !C.name) C.kind = 'tell';
  // 失われた一語は、終章の途中まで画面に出ない約束。その後ろだけ使ってよい
  const cut = file === 'story/ch6.js' ? src.indexOf('S.ui.draw(') : -1, pro = file === 'story/ch6.js' ? src.indexOf('export const pro') : -1;
  const free = (cut >= 0 && n.start > cut && n.start < pro) || C.when === '結末のあと';
  delete C.tag; return { ...C, scene, free, list };
}

export function extract(read = f => readFileSync(SRC + f, 'utf8')) {
  const all = [], seen = new Map();
  for (const file of FILES) for (const e of scan(file, read(file))) {
    let id = `${e.scene}-${hash(e.text)}`; const k = seen.get(id);
    if (k) { if (e.scene === 'memory' && k.unit === e.unit) { k.at.push([e.start, e.end]); continue; } let i = 2; while (seen.has(`${id}.${i}`)) i++; id += '.' + i; }
    if (e.kind === 'say' && e.who === 'lila0') e.name = 'リラ(思い出)'; const r = { id, file, scene: e.scene, kind: e.kind, who: e.who, name: e.name || NAME[e.who] || CAST[e.who]?.name || BOSSES[e.who]?.name || (e.who === 'hero' ? '主人公' : e.who), face: FACE[e.face] || '', when: e.when, text: e.text, free: e.free, vars: e.vars, tpl: e.tpl, unit: e.unit, list: e.list, at: [[e.start, e.end]] };
    seen.set(id, r); all.push(r);
  }
  const groups = [], scenes = []; const S = { ...SCENES, quest: Object.fromEntries(Object.keys(QUESTS).map(k => ['quest.' + k, QUESTS[k].name])) }, used = [...new Set(all.map(r => r.scene))];
  S.talk = { ...Object.fromEntries(used.filter(s => s.startsWith('talk.')).map(s => [s, s.startsWith('talk.guard') ? '門番 ' + s.at(-1) : CAST[s.slice(5)]?.name || s.slice(5)])), ...Object.fromEntries(used.filter(s => s.startsWith('chat.')).map(s => [s, s === 'chat.rumor' ? '酒場のうわさ' : (TOWN[s.slice(5)] || s.slice(5)) + 'の人たち'])) };
  for (const [g, title] of GROUPS) { groups.push({ id: g, title }); for (const s in S[g]) if (used.includes(s)) scenes.push({ id: s, group: g, title: S[g][s] }); }
  const lost = used.filter(s => !scenes.some(x => x.id === s)); if (lost.length) throw new Error('見出しのない場面: ' + lost.join(' '));
  const order = new Map(scenes.map((s, i) => [s.id, i])); return { groups, scenes, lines: all.map((r, i) => [r, i]).sort((a, b) => order.get(a[0].scene) - order.get(b[0].scene) || a[1] - b[1]).map(x => x[0]) };
}

// 頁に渡す形。一行に一件
export function pageJson(D = extract()) {
  const L = D.lines.map(r => { const o = { id: r.id, s: r.scene, k: r.kind, w: r.who, n: r.name, t: r.text }; if (r.face) o.f = r.face; if (r.when) o.c = r.when; if (r.free) o.free = 1; if (r.vars && Object.keys(r.vars).length) o.v = Object.keys(r.vars); if (/story\/ch\d/.test(r.file)) o.hero = 1; return JSON.stringify(o); });
  return `{"groups":${JSON.stringify(D.groups)},\n"scenes":[\n${D.scenes.map(s => JSON.stringify(s)).join(',\n')}\n],\n"lines":[\n${L.join(',\n')}\n]}\n`;
}

// 文を、ソースの書き方に戻す
const quote = s => "'" + s.replace(/\\/g, '\\\\').replace(/'/g, "\\'").replace(/\r?\n/g, '\\n') + "'";
export function literal(text, r) {
  const V = { ...(r.vars || {}) }; if (/story\/ch\d/.test(r.file)) V.主人公 ||= 'S.st.p.name';
  const used = [...text.matchAll(/\{([^{}]+)\}/g)].map(m => m[1]), known = used.filter(w => V[w]);
  if (r.vars && known.length !== used.length) throw new Error('知らない差しこみ {' + used.find(w => !V[w]) + '}');
  if (!known.length) return quote(text);
  return '`' + text.split(/(\{[^{}]+\})/).map((p, i) => i % 2 && V[p.slice(1, -1)] ? '${' + V[p.slice(1, -1)] + '}' : p.replace(/\\/g, '\\\\').replace(/`/g, '\\`').replace(/\$\{/g, '\\${')).join('') + '`';
}

// 直しをソースへ。write(file, 中身) で書く
export function apply(edits, read = f => readFileSync(SRC + f, 'utf8'), write = (f, s) => writeFileSync(SRC + f, s)) {
  const D = extract(read), by = new Map(D.lines.map(r => [r.id, r])), jobs = {}, done = [], failed = [], later = [];
  for (const e of edits) {
    const r = by.get(e.id), no = why => failed.push({ id: e.id, why, was: e.was, now: e.now });
    if (!r) { no('今のソースに、その文がない'); continue; } if (e.was != null && e.was !== r.text) { no('元の文が、今のソースとちがう'); continue; }
    const J = []; try {
      const live = r.list ? r.list.arr.elements.length - (jobs[r.file] || []).filter(j => j.cut === r.list.arr).length : 0;
      if (e.cut) { if (!r.list || live <= (r.list.min || 1)) throw new Error('前後と結びついた文なので、手で消す'); const el = r.list.el, L = r.list.arr.elements, i = L.indexOf(el); J.push(i < L.length - 1 ? { s: el.start, e: L[i + 1].start, t: '', cut: r.list.arr } : { s: L[i - 1].end, e: el.end, t: '', cut: r.list.arr }); }
      else if (e.now != null && e.now !== r.text) { if (!e.now.trim()) throw new Error('空の文'); const now = r.text.match(/^\s*/)[0] + e.now.trim() + r.text.match(/\s*$/)[0]; for (const [s, t] of r.at) J.push({ s, e: t, t: literal(now, r) }); }
      const add = (e.add || []).filter(a => a.text?.trim()); if (add.length) { if (!r.list) throw new Error('足す場所を、手で決める'); const a = add.map(a => r.list.form === 'who' ? a.who ? `['${a.who}', ${literal(a.text.trim(), r)}, 'neutral']` : literal(a.text.trim(), r) : literal(a.text.trim(), r)).join(', '); if (e.cut) J[0].t = J[0].t || ''; J.push({ s: r.list.el.end, e: r.list.el.end, t: ', ' + a, ins: 1 }); }
      if (e.cut && add.length) throw new Error('消して足す文は、手で直す');
    } catch (x) { no(x.message); continue; }
    if (J.length) { const Q = jobs[r.file] ||= []; if (J.some(j => Q.some(q => j.s < q.e && q.s < j.e))) { later.push(e); continue; } Q.push(...J); done.push(e.id); }
  }
  const files = {}; for (const f in jobs) { let s = read(f); const J = jobs[f].sort((a, b) => b.s - a.s || (b.ins ? 1 : 0) - (a.ins ? 1 : 0)); for (const j of J) s = s.slice(0, j.s) + j.t + s.slice(j.e); parse(s, { ecmaVersion: 'latest', sourceType: 'module' }); files[f] = s; }
  for (const f in files) write(f, files[f]);
  // 文の差しこみの中に、もう一つ文が入っている所は、書いてから読みなおして続ける
  if (later.length && done.length) { const M = {}, q = apply(later, f => M[f] ?? files[f] ?? read(f), (f, s) => { M[f] = s; write(f, s); }); done.push(...q.done); failed.push(...q.failed); for (const f of q.files) files[f] ??= 1; }
  return { done, failed, files: Object.keys(files) };
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [, , cmd, path, dry] = process.argv;
  if (cmd === 'extract') { const D = extract(); writeFileSync(path, pageJson(D)); console.log(`${D.scenes.length} 場面 ${D.lines.length} 文 → ${path}`); }
  else if (cmd === 'apply') { const E = JSON.parse(readFileSync(path, 'utf8')), r = apply(Array.isArray(E) ? E : Object.values(E), undefined, dry ? () => {} : undefined); console.log(`${r.done.length} 件を書き戻した${dry ? '(ためし)' : ''} ${r.files.join(' ')}`); for (const f of r.failed) console.log(`手で: ${f.id} ${f.why}\n   ${f.was}${f.now ? '\n → ' + f.now : ''}`); }
  else console.log('extract <出す先.json> | apply <直し.json> [--dry]');
}
