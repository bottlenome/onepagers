// 特性: 身につけているだけで効く力。修行で一つ覚える(次を覚えると、前のは消える)か、武具についてくる
// 技とちがって、どの職でも、何とでも組み合わせられる。効き目は src/game/combat.js と rules.js の odds にある
// train = 修行の代金。ないものは、迷宮でまれに拾う武具にしかつかない
export const TRAITS = {
  // 修行で覚える
  body: { name: '体づくり', train: 80, desc: '育つとき、HPの成長率+20%。' },
  light: { name: '身軽', train: 120, desc: '敵の攻撃を、見かわしやすくなる。速いほど、よくかわす。' },
  eye: { name: '見きわめ', train: 300, desc: '会心の率+12%。' },
  weaken: { name: '弱化', train: 400, desc: '攻撃が当たるたび、相手の能力がぜんぶ下がっていく。動きが鈍って、攻撃も外しやすくなる。' },
  thorn: { name: 'いばら', train: 400, desc: '受けた傷を、2倍にして相手に返す。お城の闘技場では、半分だけ返す。' },
  grit: { name: '底力', train: 500, desc: '減っているHPが大きいほど、与えるダメージがふえる。HP4につき1%。もとのHPが多い人ほど、強くなる。' },
  thrift: { name: '節約', train: 600, desc: '技のMPが半分になる。' },
  leech: { name: '吸命', train: 900, desc: '与えたダメージの3%、HPが戻る。' },
  // 迷宮の武具だけ
  stand: { name: '踏んばり', desc: '攻撃を受けても、ひるまない。' },
  rampart: { name: '城壁', desc: '防御の40%を、武器の攻撃に足す。' },
  riposte: { name: 'かえし刃', desc: '攻撃をかわすと、次の一撃が2.5倍になる。' },
  twice: { name: 'こだま', desc: '4回に1回、同じ攻撃がもう一度当たる。' },
  bare: { name: '名なし', desc: '無職のあいだ、HPのほかの成長率がすべて+10%。' },
  last: { name: 'しぶとさ', desc: '倒れるほどの攻撃を受けても、一度の戦いに一度だけ、HP1で踏みとどまる。' },
  flow: { name: '勢い', desc: '攻撃を当てるたび、ダメージが5%ずつふえる。50%まで。攻撃を受けると、もとに戻る。' },
  tide: { name: '満ち潮', desc: 'MPが8割より多いあいだ、魔法のダメージが40%ふえる。' },
  haste: { name: '早回し', desc: '技の待ち時間が3割短くなる。' },
  gamble: { name: 'ばくち', desc: '育つとき、成長率が半分になり、一段が2倍になる。大当たりも、大はずれもふえる。' },
  both: { name: '両手', desc: '攻撃と魔攻の高いほうで、武器の攻撃も魔法も放てる。' },
  duel: { name: '一騎打ち', desc: '相手がひとりのとき、与えるダメージが25%ふえる。' },
  // 迷宮の奥のボスの武具だけ
  wrath: { name: '逆鱗', desc: '攻撃を受けるたび、与えるダメージが6%ずつふえる。60%まで。8秒のあいだ受けないと、もとに戻る。' },
  post: { name: '不動', desc: '立ち止まっているあいだ、受けるダメージが20%減る。' },
  roam: { name: '渡り歩き', desc: '就いたことのある職ひとつにつき、与えるダメージが2%ふえる。' },
};
// 迷宮のめったに出ない武具。[落とす魔物: 品]
export const RELIC = { mimic: 'miner_belt', dark_knight: 'black_sword', unicorn: 'wind_feather', dark_elf: 'twin_bow', dullahan: 'headless_mail', ghost: 'nameless_ring', vampire: 'dew_dagger', lich: 'star_robe', arch_demon: 'gambler_dice', chaos_knight: 'clock_hand', legend_mage: 'two_staff', ancient_knight: 'century_sword', boss_dragon: 'fang_sword', boss_heath: 'gate_mail', boss_majin: 'roam_amulet' };
export const RELIC_RATE = .02, BOSS_RATE = .02;   // ふつうの魔物と、奥のボス
// 修行をつけてくれる人と、教えられる特性(町 → 特性)
export const TRAINER = { town1: ['body', 'light'], porttown: ['eye', 'weaken', 'body'], castle: ['grit', 'thorn', 'weaken'], minetown: ['body', 'grit'], elfvillage: ['light', 'thrift', 'eye'], lasttown: ['body', 'light', 'eye', 'weaken', 'thorn', 'grit', 'thrift', 'leech'] };
// 効き目の大きさ
export const TK = { body: .20, light: 1.3, eye: .12, weakStep: .04, weakMax: .40, weakBoss: .4, weakT: 12, thorn: 2, thornDuel: .5, gritPer: 400, gritMax: 1.5, thrift: .5, leech: .03, rampart: .4, riposte: 2.5, twice: .25, bare: .10, flow: .05, flowMax: 10, tide: 1.4, haste: .7, gamble: 2, duel: 1.25, wrath: .06, wrathMax: 10, wrathT: 8, post: .2, roam: .02 };
