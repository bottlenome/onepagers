// 物語の道筋。near=近づくと始まる talk=話すと始まる enter=内部へ入る kill=数をたおす area=その地に入る
import { ch1 } from './ch1.js'; import { ch2, ch3 } from './ch2.js'; import { ch4, ch5 } from './ch4.js'; import { ch6, fin, pro, deep } from './ch6.js';
const A = ['lila'], B = ['lila', 'bartolo'], C = ['lila', 'bartolo', 'nerine'];
export const CHAPTERS = ['', '始まりの町', '港町', '竜の鉱山', '迷いの森', '古城の約束', '終頁の塔', '手'];
export const STEPS = [
  { id: 'c0', ch: 0, party: [], scene: pro.open, fight: { id: 'boss_dragon', at: ['mine', 'boss'], pro: 1, opt: { hp: .5 }, music: 'dragon', cheat: { dmg: 1.25, def: .3 } }, after: pro.white, inner: 'mine', from: ['mine', 'boss_c'] },
  { id: 'c1_wake', ch: 1, party: A, auto: 1, scene: ch1.wake, start: ['lilac', 'statue_c'] },
  { id: 'c1_inn', ch: 1, party: A, obj: '宿屋のマルタに会う', talk: 'marta', at: ['town1', 'inn'], scene: ch1.inn, tip: 'move' },
  { id: 'c1_guild', ch: 1, party: A, obj: '冒険者ギルドで登録する', talk: 'karla', at: ['town1', 'guild'], scene: ch1.guild },
  { id: 'c1_hunt', ch: 1, party: A, obj: '町の外の魔物を三体たおす', kill: 3, foe: 'slime', at: [-402, 372], tip: 'fight' },
  { id: 'c1_report', ch: 1, party: A, obj: 'カルラに報告する', talk: 'karla', at: ['town1', 'guild'], scene: ch1.report },
  { id: 'c1_yona', ch: 1, party: A, obj: '転職場のヨナを訪ねる', talk: 'yona', at: ['town1', 'job'], scene: ch1.yona },
  { id: 'c1_field', ch: 1, party: A, obj: '東の畑へ急ぐ', near: 11, at: ['farm', 'npc1'], scene: ch1.field, fight: { id: 'boss_beast', at: ['farm', 'blank_c'], cheat: { dmg: 3.4, def: .22 }, auto: 1, tip: 'auto', music: 'battle' }, after: ch1.fieldAfter },
  { id: 'c1_mayor', ch: 1, party: A, obj: '町長に会う', talk: 'mayor', at: ['town1', 'mayor'], scene: ch1.mayor, then: ch1.night },
  { id: 'c2_road', ch: 2, party: A, obj: '街道を東へ。隊商の休み場をめざす', near: 17, at: ['camp', 'fire'], lv: 8, scene: ch2.camp, fight: { id: 'boss_bandit', at: ['camp', 'boss'], mob: ['bandit', 3, 9], tip: 'stance', music: 'boss', party: B }, after: ch2.campAfter },
  { id: 'c2_port', ch: 2, party: B, obj: '港町へ', near: 14, at: ['porttown', 'gate_n'], scene: ch2.port },
  { id: 'c2_irma', ch: 2, party: B, obj: '転職官イルマに手紙を届ける', talk: 'irma', at: ['porttown', 'job'], scene: ch2.irma },
  { id: 'c2_lantern', ch: 2, party: B, obj: '日暮れを待って、岸壁へ', near: 6, at: ['porttown', 'quay3'], scene: ch2.lantern },
  { id: 'c3_gate', ch: 3, party: B, obj: '山道をのぼる。岩が、道をふさいでいる', near: 15, at: [287, 408, 2.03], lv: 15, scene: ch3.gate, fight: { id: 'boss_gate', at: [298, 402.5, -1.11], music: 'boss', fall: 'down' }, after: ch3.gateAfter },
  { id: 'c3_town', ch: 3, party: B, obj: '山道をのぼり、鉱山の町へ', near: 14, at: ['minetown', 'gate_w'], lv: 17, scene: ch3.town },
  { id: 'c3_miner', ch: 3, party: B, obj: '鉱夫頭に話を聞く', talk: 'miner', at: ['minetown', 'miner_boss'], scene: ch3.miner },
  { id: 'c3_enter', ch: 3, party: B, obj: '坑口から鉱山へ入る', enter: 'mine', at: ['minegate', 'door'], lv: 21, scene: ch3.enter },
  { id: 'c3_deep', ch: 3, party: B, obj: '鉱山の底をめざす', inner: 'mine', near: 8, at: ['mine', 'lift2'], scene: ch3.deep },
  { id: 'c3_dragon', ch: 3, party: B, obj: '奥で待つものに会う', inner: 'mine', near: 9, at: ['mine', 'boss_c'], lv: 26, scene: ch3.dragon, fight: { id: 'boss_dragon', at: ['mine', 'boss'], music: 'dragon', fall: 'down' }, after: ch3.dragonAfter, then: ch3.doll },
  { id: 'c4_castle', ch: 4, party: B, obj: '街道を戻り、城下町へ', near: 14, at: ['castle', 'gate_e'], scene: ch4.castle },
  { id: 'c4_king', ch: 4, party: B, obj: '王城の扉へ', press: '王城に入る', near: 5, at: ['castle', 'keep_door_c'], scene: ch4.king },
  { id: 'c4_forest', ch: 4, party: B, obj: '北西の街道から、迷いの森へ', near: 20, at: [-205, -182], lv: 24, scene: ch4.ambush },
  { id: 'c4_village', ch: 4, party: C, obj: '森をぬけて、エルフの里へ', near: 13, at: ['elfvillage', 'gate_se'], scene: ch4.village },
  { id: 'c4_laurel', ch: 4, party: C, obj: '魔の森の奥、根の玉座へ', near: 13, at: ['demon', 'entry'], lv: 28, scene: ch4.laurel, fight: { id: 'boss_laurel', at: ['demon', 'throne'], music: 'laurel' }, after: ch4.laurelAfter, then: ch4.leave },
  { id: 'c5_last', ch: 5, party: C, obj: '荒野をこえて、最後の街へ', near: 14, at: ['lasttown', 'gate_s'], lv: 27, scene: ch5.last },
  { id: 'c5_gate', ch: 5, party: C, obj: '南東の古城へ', near: 15, at: ['castlegate', 'door_c'], scene: ch5.gate },
  { id: 'c5_lib', ch: 5, party: C, obj: '古城に入り、図書室を調べる', enter_: 'oldcastle', near: 7, at: ['oldcastle', 'library_c'], gate: ['castlegate', 'door'], scene: ch5.library },
  { id: 'c5_heath', ch: 5, party: C, obj: '古城の奥の、円卓の間へ', near: 9, at: ['oldcastle', 'boss_c'], gate: ['castlegate', 'door'], lv: 28, scene: ch5.heath, fight: { id: 'boss_heath', at: ['oldcastle', 'boss'], music: 'boss' }, after: ch5.heathAfter, then: ch5.night },
  { id: 'c6_gate', ch: 6, party: C, obj: '北東の塔へ', near: 15, at: ['towergate', 'door_c'], scene: ch6.gate },
  { id: 'c6_m1', ch: 6, party: C, obj: '終頁の塔をのぼる', near: 8, at: ['tower', 'mem1_c'], gate: ['towergate', 'door'], lv: 28, scene: ch6.m1 },
  { id: 'c6_m2', ch: 6, party: C, obj: '塔をのぼる', near: 8, at: ['tower', 'mem2_c'], gate: ['towergate', 'door'], scene: ch6.m2 },
  { id: 'c6_m3', ch: 6, party: C, obj: '塔をのぼる', near: 8, at: ['tower', 'mem3_c'], gate: ['towergate', 'door'], scene: ch6.m3 },
  { id: 'c6_m4', ch: 6, party: C, obj: '塔をのぼる', near: 8, at: ['tower', 'mem4_c'], gate: ['towergate', 'door'], scene: ch6.m4 },
  { id: 'c6_m5', ch: 6, party: C, obj: '塔をのぼる', near: 8, at: ['tower', 'mem5_c'], gate: ['towergate', 'door'], scene: ch6.m5 },
  { id: 'c6_top', ch: 6, party: C, obj: '頂上へ', near: 10, at: ['tower', 'boss_c'], gate: ['towergate', 'door'], lv: 30, scene: ch6.top, fight: { id: 'boss_majin', at: ['tower', 'boss'], music: 'final1' }, after: ch6.crack },
  { id: 'c6_sion', ch: 6, party: C, obj: 'シオンを止める', near: 14, at: ['tower', 'boss_c'], gate: ['towergate', 'door'], fight: { id: 'boss_sion', at: ['tower', 'boss'], music: 'final2', mid: .2, midScene: ch6.words }, after: ch6.sion },
  { id: 'c7_end', ch: 7, party: C, auto: 1, start: ['tower', 'boss_c'], chain: [fin.page, fin.world, fin.credits, fin.home] },
  { id: 'end', ch: 7, party: C, obj: '' },
];
export const INDEX = Object.fromEntries(STEPS.map((s, i) => [s.id, i]));
export const EXTRA = { deepOpen: deep.open, deepEnter: deep.enter, four: deep.four, bye: deep.bye };
// はじめて負けたあとの場面。at: 目をさます所
export const LOSS = { boss_gate: { scene: ch3.gateLost, at: ['porttown', 'job_c'] }, boss_dragon: { scene: ch3.dragonLost, at: ['minetown', 'gate_w'] } };
export const TIPS = {
  move: ['歩く・見まわす', '{move}で歩く。{cam}で見まわす。{sprint}で走る。光る道しるべが、次の行き先。', '画面の左側をなぞると歩く。右側をなぞると見まわす。{dodge}の長押しで走る。光る道しるべが、次の行き先。'], fight: ['戦い', '{atk}で攻撃、{dodge}で回避。技は{skill}。敵の足もとが朱に染まったら、離れるか、直前でよけよう。', '{atk}で攻撃、{dodge}で回避。まわりの丸は、技。敵の足もとが朱に染まったら、離れるか、直前でよけよう。'], auto: ['オート戦闘', '{auto}で、身体の記憶にまかせて戦える。手を動かせば、いつでも自分の手に戻る。'], stance: ['作戦', '{stance}で切り替え。猛攻は速く重く、標準はほどよく、堅守は受けて癒やす。オートの戦い方も変わる。'], perfect: ['見切り', '当たる直前でよけると、時がゆるむ。危険をおかした分だけ、大きな隙ができる。'], brk: ['崩し', '敵の白い帯を削りきると、体勢が崩れて大きな一撃が入る。技と重い攻撃がよく効く。'], res: ['共鳴', '鍛えた道具がふるえると、共鳴がたまる。満ちると、力があふれる。'], job: ['転職', '下級職に転職するとレベルは1に戻るが、のびた力の半分が身体に残る。上級職の技は、手を離れる。ただし「無職」になれば、ふたつまで持っていける。'], bare: ['職のない身体', '受け継いだ技を使える。のびは小さい。…闘技場の客は、職のない挑戦者を、とりわけ好むという。ただし、負けるまで。'], grow: ['身につけて育つ', '武器・防具・飾りと、枠に入れた技は、育つあいだ、のびる力を変える。のばすかわりに、のびにくくするものもある。どの職を、どの順で、何を着けてめぐるか。それが、そのまま身体になる。のび方は運で変わり、同じ道でも、毎回ちがう。'],
  train: ['修行と特性', '町の腕ききに「教わる」と、特性がひとつ身につく。次を教わると、前のは消える。転職しても、消える。武具についている特性もあり、いくつでも重ねて効く。'], guest: ['お城の闘技場', 'ほかの人が育てた主人公と、一対一で戦える。まずは見本の八人から。自分の栞を友だちに渡せば、相手は「いまのあなた」と戦える。'], relic: ['めったに出ない武具', '迷宮の魔物は、ごくまれに、特別な武具を落とす。その武具にしかない特性がついている。魔物の頁に、だれが持っているかが残る。'], blaze: ['逃げ場のない一撃', '足もとが、ぜんぶ染まる一撃は、よけられない。堅守で受けるか、身体に積んだ力で受けきる。'], flower: ['花言葉', '花を見つけると、リラが押し花にする。花言葉には、まだ読めない字がある。'], blank: ['余白', '白くなった土地。長くいると、体力が少しずつ薄れていく。'], rain: ['雨', '雨は足音を消す。魔物は気づきにくくなり、不意打ちの一撃は1.5倍。雷の技はよく通り、火の技は弱まる。'], lair: ['奥のボス', '一度たおした奥のボスは、この部屋で何度でも湧く。強さは同じ。たおすと傷が癒え、ごくまれに、そのボスだけの武具を落とす。'], stone: ['道しるべの石', '触れた石へは、転移の巻物か、ほかの石からいつでも飛べる。'], ult: ['必殺', '金の環が満ちたら{ult}。当てるほど、見切るほど、早くたまる。'],
};
