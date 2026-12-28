// 原作 browser-rpg の表をそのまま引き継いだ数値(職業・装備・品物・店・製作)
export const STATS = ['hp', 'mp', 'atk', 'def', 'matk', 'mdef', 'spd'];
export const STAT_NAME = { hp: 'HP', mp: 'MP', atk: '攻撃', def: '防御', matk: '魔攻', mdef: '魔防', spd: '速さ' };
export const INIT = { hp: 35, mp: 10, atk: 5, def: 5, matk: 5, mdef: 5, spd: 5 };
export const MAX_LV = 30, MAX_ENH = 10, CARRY = .5, CARRY_MEMORY = .55, BAG_MAX = 40, DEATH_LOSS = .15, BANK_FEE = .05, STORE_FEE = 10;
export const ENH_RATE = [.90, .80, .70, .55, .40, .30, .20, .15, .10, .05];
// 武具で、のびがどれだけ変わるか。原作の値のままだと4周育てても5%しか変わらず、選ぶ意味がなかったので4倍にする
export const GEAR_GROW = 4;
// 武具は、何かをのばすかわりに、何かをのびにくくする(上がる分の合計に対する割合)。HP は値が大きいので、ほかの 2.4 倍で数える
export const GEAR_DOWN = .6, HP_UNIT = 2.4, DOWN_OF = { sword: 'mdef', dagger: 'def', staff: 'atk', bow: 'hp', heavy: 'spd', light: 'mdef', robe: 'def', power: 'matk', guard_acc: 'spd', magic_acc: 'atk', speed: 'hp', hp_acc: 'spd' };
// のびの一段。レベルが上がるたび、能力ごとに「一段のびるか、のびないか」を決める。一段を大きく、当たる見こみを半々くらいにして、周ごとの出来に差が出るようにする
// (平均は、毎回きまった数だけのびる作りと同じ。育ての運は、100周のうち最高の1周で、平均より2〜3割高い)
export const STEP = { hp: 4, mp: 4, atk: 8, def: 8, matk: 8, mdef: 8, spd: 8 };
// 外れが続いたとき、かならず当たるまでの借り(段の数)。はじめの1周は、運の悪い人が先へ進めなくならないように短い
export const DUE = [1.5, 3];
export const STRATS = [
  { id: 'fury', name: '猛攻', color: '#d8563f', desc: '物理のダメージ+30%。守りは手薄になり、受けるダメージ+15%。' },
  { id: 'even', name: '標準', color: '#5f8a72', desc: 'MPの戻りが2倍。仲間が早めに癒してくれる。' },
  { id: 'calm', name: '堅守', color: '#35507a', desc: '魔法のダメージ+30%。守りを固め、受けるダメージ−30%。' },
];
export const RES = {
  fury: { name: '猛る刃', strat: 'fury', how: '猛攻のまま、武器で斬り続ける', get: '8秒間、斬撃が刃となって飛ぶ' },
  surge: { name: '魔力の奔流', strat: 'calm', how: '堅守のまま、魔法を当て続ける', get: '次の3回の魔法がMPなしで1.5倍' },
  counter: { name: '反撃の構え', strat: 'calm', how: '堅守で攻撃に耐え、猛攻に切り替える', get: '受けた痛みを衝撃にして返す' },
  chain: { name: '一閃の連鎖', strat: null, how: '会心の一撃を重ねる', get: '8秒間、会心のたびに追撃が走る' },
};
export const RES_OF = { sword: 'fury', dagger: 'chain', staff: 'surge', bow: 'chain', heavy: 'counter', light: 'chain', robe: 'surge' };
export const RES_DROP = { grassland: ['shining_scale', .30], mountain: ['gleaming_ore', .25], mine: ['gleaming_ore', .30], lost_forest: ['spirit_drop', .25], demon_forest: ['spirit_drop', .30], wasteland: ['shining_scale', .25], old_castle: ['grudge_shard', .25], old_castle_hidden: ['grudge_shard', .30], last_dungeon: ['spirit_drop', .25] };

const st = (hp, mp, atk, def, matk, mdef, spd) => ({ hp, mp, atk, def, matk, mdef, spd });
export const JOBS = {
  warrior: { name: '戦士', type: 'basic', weapon: 'sword', desc: '高いHPと攻撃力を持つ前衛職。鍛えるほど体力の伸びが著しい。', passive: ['頑強', '受けるダメージを10%減らす'], base: st(5, 0, 2, 2, 0, 0, 1), rate: st(.80, .20, .50, .50, .10, .15, .30) },
  mage: { name: '魔法使い', type: 'basic', weapon: 'staff', desc: '強力な魔法で攻撃する後衛職。魔力の成長が目覚ましい。', passive: ['魔力の泉', '時間とともにMPが多く戻る'], base: st(3, 3, 0, 0, 2, 2, 0), rate: st(.40, .80, .10, .15, .70, .60, .25) },
  priest: { name: '僧侶', type: 'basic', weapon: 'staff', desc: '回復魔法を使えるバランス型。精神力の伸びに優れる。', passive: ['祝福', '戦いに勝つとHPが10%戻る'], base: st(4, 2, 1, 1, 1, 2, 0), rate: st(.60, .70, .30, .35, .40, .60, .25) },
  thief: { name: '盗賊', type: 'basic', weapon: 'dagger', desc: '素早さに優れた軽快な職業。鍛えるほど速さが際立つ。', passive: ['宝探し', '敵が物を落としやすくなる'], base: st(3, 1, 2, 1, 0, 0, 3), rate: st(.50, .30, .55, .20, .15, .20, .80) },
  knight: { name: '騎士', type: 'advanced', weapon: 'sword', desc: '鉄壁の守りを誇る上級戦士。', base: st(6, 1, 3, 3, 0, 1, 0), rate: st(.95, .30, .65, .75, .10, .35, .20), skills: [[3, 'shield_bash'], [8, 'power_strike'], [15, 'iron_wall'], [25, 'devastating_blow']] },
  archmage: { name: '魔導士', type: 'advanced', weapon: 'staff', desc: '最強の攻撃魔法を操る魔術師。', base: st(3, 4, 0, 0, 3, 2, 0), rate: st(.45, .90, .10, .15, .85, .70, .20), skills: [[3, 'fireball'], [8, 'blizzard'], [15, 'thunder'], [25, 'meteor']] },
  paladin: { name: '聖騎士', type: 'advanced', weapon: 'sword', desc: '攻守回復のオールラウンダー。', base: st(5, 2, 2, 2, 1, 2, 0), rate: st(.80, .60, .50, .55, .35, .55, .25), skills: [[3, 'holy_light'], [8, 'divine_shield'], [15, 'judgment'], [25, 'sacred_blade']] },
  ninja: { name: '忍者', type: 'advanced', weapon: 'dagger', desc: '圧倒的な速さと一撃必殺の暗殺者。', base: st(4, 1, 3, 1, 0, 1, 4), rate: st(.55, .35, .70, .25, .15, .25, .90), skills: [[3, 'shadow_strike'], [8, 'smoke_bomb'], [15, 'twin_strike'], [25, 'fatal_blow']] },
  sage: { name: '賢者', type: 'advanced', weapon: 'staff', desc: '攻撃魔法と回復魔法を両立する知者。', base: st(3, 3, 0, 1, 2, 2, 1), rate: st(.50, .75, .10, .30, .75, .70, .30), skills: [[3, 'heal'], [8, 'fire'], [15, 'ice'], [25, 'holy']] },
  jobless: { name: '無職', type: 'none', weapon: 'fist', desc: 'どの職の名も刻まない。のびは、どの職より小さい。武具と技だけが、育ち方を決める。', passive: ['手が覚えている', '前の職で覚えた技から、ふたつを受け継ぐ'], base: st(4, 1, 1, 1, 1, 1, 1), rate: st(.50, .20, .20, .20, .20, .20, .20) },
  hero: { name: '勇者', type: 'hidden', weapon: 'sword', desc: 'だれの名も借りずに、勝ちぬいた人の職。すべての力が、よくのびる。前の職の技も、ふたつ受け継ぐ。', passive: ['あきらめない', 'HPが半分を切ると、与えるダメージが25%ふえる'], base: st(5, 2, 2, 2, 2, 2, 1), rate: st(.80, .60, .80, .70, .70, .70, .60), skills: [[3, 'dawn_slash'], [8, 'rally'], [15, 'four_hands'], [25, 'last_line']] },
  rune_knight: { name: 'ルーンナイト', type: 'advanced', weapon: 'sword', desc: '符術と剣術を組み合わせた魔法剣士。', base: st(5, 2, 3, 1, 0, 3, 0), rate: st(.75, .40, .60, .30, .15, .65, .20), skills: [[3, 'rune_slash'], [8, 'rune_ward'], [15, 'rune_strike'], [25, 'rune_burst']] },
};
export const BASIC = ['warrior', 'mage', 'priest', 'thief'], ADVANCED = ['knight', 'archmage', 'paladin', 'ninja', 'sage', 'rune_knight'], ADV_LV = 15;

// 装備: [id, 名, 枠, 種, 値段, 耐久, 能力, 成長, 共鳴率, 特性(traits.js)]
export const EQUIPS = {};
for (const [id, name, slot, sub, price, dur, s, g, res, t] of [
  ['wooden_stick', '木の棒', 'weapon', 'sword', 10, 15, { atk: 2 }, {}, 0], ['copper_sword', '銅の剣', 'weapon', 'sword', 50, 25, { atk: 5 }, { atk: .05 }, .05], ['iron_sword', '鉄の剣', 'weapon', 'sword', 200, 35, { atk: 10 }, { atk: .08 }, .10], ['steel_sword', '鋼の剣', 'weapon', 'sword', 500, 45, { atk: 18 }, { atk: .10 }, .12], ['mithril_sword', 'ミスリルの剣', 'weapon', 'sword', 1500, 60, { atk: 30 }, { atk: .12 }, .15], ['legendary_sword', '伝説の剣', 'weapon', 'sword', 0, 100, { atk: 50 }, { atk: .15 }, .20], ['orichalcum_sword', 'オリハルコンの剣', 'weapon', 'sword', 0, 0, { atk: 60 }, { atk: .18 }, .25],
  ['dagger', 'ダガー', 'weapon', 'dagger', 30, 20, { atk: 3, spd: 2 }, { spd: .05 }, .05], ['ninja_blade', '忍者刀', 'weapon', 'dagger', 500, 30, { atk: 12, spd: 5 }, { atk: .05, spd: .08 }, .15], ['elf_dagger', 'エルフの短剣', 'weapon', 'dagger', 1200, 45, { atk: 22, spd: 9 }, { atk: .07, spd: .10 }, .15],
  ['wooden_staff', '木の杖', 'weapon', 'staff', 15, 15, { matk: 3 }, {}, 0], ['magic_staff', '魔法の杖', 'weapon', 'staff', 200, 30, { matk: 10 }, { matk: .08 }, .10], ['sage_staff', '賢者の杖', 'weapon', 'staff', 700, 40, { matk: 18 }, { matk: .10 }, .12], ['spirit_staff', '精霊の杖', 'weapon', 'staff', 1200, 50, { matk: 25, mdef: 8 }, { matk: .12 }, .15], ['demon_staff', '魔王の杖', 'weapon', 'staff', 0, 0, { matk: 40, mdef: 12 }, { matk: .15 }, .20],
  ['short_bow', '狩人の弓', 'weapon', 'bow', 60, 25, { atk: 5, spd: 1 }, { spd: .04 }, .05], ['elf_bow', 'エルフの弓', 'weapon', 'bow', 1200, 50, { atk: 25, spd: 8 }, { atk: .08, spd: .08 }, .15],
  ['cloth', '布の服', 'armor', 'light', 10, 0, { def: 2 }, {}, 0], ['leather', '皮の鎧', 'armor', 'light', 80, 0, { def: 5 }, { def: .05 }, .05], ['chainmail', '鎖帷子', 'armor', 'heavy', 300, 0, { def: 12 }, { def: .08 }, .08], ['iron_armor', '鉄の鎧', 'armor', 'heavy', 700, 0, { def: 20 }, { def: .10 }, .10], ['mithril_armor', 'ミスリルの鎧', 'armor', 'heavy', 2000, 0, { def: 30, mdef: 10 }, { def: .12 }, .15], ['spirit_armor', '精霊の鎧', 'armor', 'heavy', 1500, 0, { def: 25, mdef: 15 }, { def: .08, mdef: .08 }, .12], ['orichalcum_armor', 'オリハルコンの鎧', 'armor', 'heavy', 0, 0, { def: 40, mdef: 15 }, { def: .15 }, .25],
  ['robe', 'ローブ', 'armor', 'robe', 60, 0, { def: 3, mdef: 5 }, { mdef: .05 }, .05], ['magic_robe', '魔法のローブ', 'armor', 'robe', 400, 0, { def: 6, mdef: 12 }, { mdef: .08 }, .10], ['elf_robe', 'エルフのローブ', 'armor', 'robe', 1200, 0, { def: 15, mdef: 20 }, { mdef: .10 }, .15], ['demon_robe', '魔王のローブ', 'armor', 'robe', 0, 0, { def: 20, mdef: 35 }, { mdef: .15 }, .20], ['ninja_garb', '忍び装束', 'armor', 'light', 350, 0, { def: 8, spd: 5 }, { spd: .05 }, .10, 'light'],
  ['power_ring', '力の指輪', 'accessory', 'power', 200, 0, { atk: 5 }, { atk: .05 }, 0], ['guard_ring', '守りの指輪', 'accessory', 'guard_acc', 200, 0, { def: 5 }, { def: .05 }, 0], ['magic_amulet', '魔力の首飾り', 'accessory', 'magic_acc', 200, 0, { matk: 5 }, { matk: .05 }, 0], ['swift_boots', '疾風のブーツ', 'accessory', 'speed', 200, 0, { spd: 5 }, { spd: .05 }, 0], ['hp_ring', '命の指輪', 'accessory', 'hp_acc', 300, 0, { hp: 30 }, { hp: .05 }, 0], ['dragon_amulet', '竜の首飾り', 'accessory', 'dragon', 0, 0, { atk: 3, def: 3, matk: 3, mdef: 3, spd: 3 }, { atk: .05, def: .05, matk: .05, mdef: .05, spd: .05 }, 0], ['pressed_flower', '押し花の栞', 'accessory', 'hp_acc', 0, 0, { hp: 15, mdef: 3 }, { hp: .05, mdef: .03 }, 0],
  ['cursed_sword', '呪われた剣', 'weapon', 'sword', 0, 80, { atk: 35, matk: 10 }, { atk: .10, matk: .05 }, .20, 'grit'], ['cursed_armor', '呪われた鎧', 'armor', 'heavy', 0, 0, { def: 22, mdef: 18 }, { def: .10, mdef: .08 }, .18, 'thorn'], ['phantom_blade', '幻影の刃', 'weapon', 'dagger', 0, 60, { atk: 30, spd: 10, matk: 10 }, { atk: .10, spd: .10 }, .20, 'eye'], ['phantom_armor', '幻影の鎧', 'armor', 'light', 0, 0, { def: 20, mdef: 20, spd: 8 }, { def: .08, mdef: .08, spd: .05 }, .18, 'light'],
  ['oathblade', '四人の剣', 'weapon', 'sword', 0, 0, { atk: 66, matk: 24, spd: 6 }, { atk: .18, matk: .10, spd: .08 }, .30],
  // 迷宮のめったに出ない武具(traits.js の RELIC)。店では売らず、作れもしない。壊れない
  ['miner_belt', '坑夫の腰帯', 'accessory', 'hp_acc', 0, 0, { hp: 45 }, { hp: .10 }, 0, 'stand'], ['black_sword', '黒鉄の剣', 'weapon', 'sword', 0, 0, { atk: 20, def: 12 }, { def: .12, atk: .05 }, .15, 'rampart'], ['wind_feather', '風切り羽', 'accessory', 'speed', 0, 0, { spd: 12 }, { spd: .10 }, 0, 'riposte'], ['twin_bow', 'ふたごの弓', 'weapon', 'bow', 0, 0, { atk: 26, spd: 6 }, { atk: .08, spd: .08 }, .18, 'twice'],
  ['headless_mail', '首なしの鎧', 'armor', 'heavy', 0, 0, { hp: 30, def: 28 }, { hp: .05, def: .08 }, .18, 'last'], ['nameless_ring', '名なしの指輪', 'accessory', 'guard_acc', 0, 0, { hp: 20, def: 6, mdef: 6 }, {}, 0, 'bare'], ['dew_dagger', '夜露の短剣', 'weapon', 'dagger', 0, 0, { atk: 30, spd: 12 }, { spd: .12 }, .20, 'flow'], ['star_robe', '星読みの衣', 'armor', 'robe', 0, 0, { mp: 40, def: 14, mdef: 24 }, { matk: .10 }, .20, 'tide'],
  ['gambler_dice', 'ばくち打ちの賽', 'accessory', 'power', 0, 0, { atk: 8, matk: 8 }, {}, 0, 'gamble'], ['clock_hand', '時計の針', 'weapon', 'dagger', 0, 0, { atk: 34, matk: 14, spd: 10 }, { atk: .10, matk: .05 }, .20, 'haste'], ['two_staff', 'ふた色の杖', 'weapon', 'staff', 0, 0, { atk: 30, matk: 34 }, { atk: .10, matk: .10, def: -.08 }, .20, 'both'], ['century_sword', '百年の剣', 'weapon', 'sword', 0, 0, { atk: 54, mdef: 12 }, { atk: .15 }, .25, 'duel'],
  // 奥のボスだけが落とす。武器・防具・飾りがひとつずつ
  ['fang_sword', '竜牙の剣', 'weapon', 'sword', 0, 0, { hp: 20, atk: 40 }, { atk: .12, hp: .05 }, .20, 'wrath'], ['gate_mail', '門番の鎧', 'armor', 'heavy', 0, 0, { hp: 40, def: 34, mdef: 8 }, { def: .12, hp: .04 }, .22, 'post'], ['roam_amulet', '旅人の首飾り', 'accessory', 'dragon', 0, 0, { atk: 5, def: 5, matk: 5, mdef: 5, spd: 5 }, { atk: .05, def: .05, matk: .05, mdef: .05, spd: .05 }, 0, 'roam'],
]) { const G = Object.fromEntries(Object.entries(g).map(([k, v]) => [k, +(v * GEAR_GROW).toFixed(2)])), d = DOWN_OF[sub], sum = Object.values(G).reduce((a, b) => a + b, 0); if (d && sum && !G[d]) G[d] = -+(sum * GEAR_DOWN * (d === 'hp' ? HP_UNIT : 1)).toFixed(2); if (G.hp > 0) G.hp = +(G.hp * HP_UNIT).toFixed(2); EQUIPS[id] = { id, name, slot, sub, price, dur, s, g: G, res, t: t || null }; }
export const SLOT_NAME = { weapon: '武器', armor: '防具', accessory: '飾り' };
export const SUB_NAME = { sword: '剣', dagger: '短剣', staff: '杖', bow: '弓', heavy: '重装', light: '軽装', robe: 'ローブ', power: '指輪', guard_acc: '指輪', magic_acc: '首飾り', speed: '靴', hp_acc: '飾り', dragon: '首飾り' };

export const ITEMS = {};
for (const [id, name, type, price, hp, mp, desc] of [
  ['herb', '薬草', 'use', 10, 30, 0, 'HPを30回復する。'], ['hi_herb', '上薬草', 'use', 50, 100, 0, 'HPを100回復する。'], ['elixir', '万能薬', 'use', 500, -1, -1, 'HPとMPをすべて回復する。'], ['magic_water', '魔法の水', 'use', 20, 0, 30, 'MPを30回復する。'], ['antidote', '毒消し', 'use', 8, 0, 0, '毒やしびれを治す。'], ['tent', 'テント', 'use', 100, -1, -1, '野外で休み、全員のHPとMPをすべて回復する。戦っている間は使えない。'], ['world_branch', '世界樹の枝', 'use', 300, -1, -1, '倒れた仲間も起こし、全員をすべて回復する。'], ['warp_scroll', '転移の巻物', 'use', 50, 0, 0, '触れたことのある道しるべの石へ、どこからでも飛べる。'],
  ['copper_ore', '銅鉱石', 'mat', 15, 0, 0, '鍛冶の素材。'], ['iron_ore', '鉄鉱石', 'mat', 40, 0, 0, '鍛冶の素材。'], ['mithril_ore', 'ミスリル鉱石', 'mat', 150, 0, 0, '鍛冶の素材。'], ['dragon_scale', '竜鱗', 'mat', 500, 0, 0, '伝説の素材。まだほのかに温かい。'], ['spirit_stone', '精霊石', 'mat', 200, 0, 0, '合成の素材。'], ['dark_crystal', '闇の結晶', 'mat', 300, 0, 0, '高位合成の素材。'], ['orichalcum', 'オリハルコン', 'mat', 800, 0, 0, '最強の鍛冶素材。'], ['cursed_bone', '呪われた骨', 'mat', 250, 0, 0, '古城の素材。'], ['phantom_cloth', '幻影の布', 'mat', 350, 0, 0, '古城・深層の素材。'],
  ['shining_scale', '光る鱗', 'mat', 120, 0, 0, '共鳴で得られる素材。微かに光を放っている。'], ['gleaming_ore', '輝く鉱石', 'mat', 200, 0, 0, '共鳴で得られる素材。内側から光が漏れている。'], ['spirit_drop', '精霊の雫', 'mat', 250, 0, 0, '共鳴で得られる素材。不思議な温もりを感じる。'], ['grudge_shard', '怨念の欠片', 'mat', 300, 0, 0, '共鳴で得られる素材。誰かの名を呼んでいる。'],
]) ITEMS[id] = { id, name, type, price, hp, mp, desc };

export const SHOPS = {
  town1_general: ['よろずや', ['copper_sword', 'dagger', 'wooden_staff', 'short_bow', 'leather', 'robe', 'herb', 'antidote', 'magic_water', 'warp_scroll']],
  port_weapon: ['武器屋', ['iron_sword', 'ninja_blade', 'magic_staff', 'short_bow']], port_armor: ['防具屋', ['chainmail', 'ninja_garb', 'magic_robe']], port_item: ['道具屋', ['herb', 'hi_herb', 'magic_water', 'antidote', 'tent', 'warp_scroll', 'swift_boots']],
  castle_item: ['御用商人', ['hi_herb', 'magic_water', 'tent', 'warp_scroll', 'sage_staff', 'magic_amulet', 'hp_ring']],
  mine_general: ['よろずや', ['steel_sword', 'iron_armor', 'power_ring', 'guard_ring', 'hi_herb', 'magic_water', 'tent', 'warp_scroll']],
  elf_weapon: ['武器屋', ['elf_dagger', 'elf_bow', 'spirit_staff', 'mithril_sword']], elf_armor: ['防具屋', ['elf_robe', 'spirit_armor', 'mithril_armor']], elf_item: ['道具屋', ['hi_herb', 'elixir', 'magic_water', 'tent', 'warp_scroll']],
  last_weapon: ['武器屋', ['mithril_sword', 'elf_dagger', 'elf_bow', 'spirit_staff', 'sage_staff']], last_armor: ['防具屋', ['mithril_armor', 'spirit_armor', 'elf_robe']], last_item: ['道具屋', ['elixir', 'hi_herb', 'magic_water', 'tent', 'world_branch', 'warp_scroll']],
};
// 合成: 失敗しても素材は戻らない
export const SYNTH = [
  [{ herb: 2 }, 'hi_herb', .80], [{ hi_herb: 1, magic_water: 1 }, 'elixir', .65], [{ spirit_stone: 1, magic_water: 1 }, 'world_branch', .70], [{ power_ring: 1, magic_amulet: 1 }, 'dragon_amulet', .40], [{ dark_crystal: 1, spirit_stone: 1 }, 'legendary_sword', .30], [{ dark_crystal: 2 }, 'dragon_amulet', .35], [{ dark_crystal: 1, spirit_stone: 1 }, 'demon_staff', .25], [{ spirit_stone: 2 }, 'demon_robe', .25],
  [{ shining_scale: 2 }, 'swift_boots', .75], [{ gleaming_ore: 2 }, 'mithril_ore', .85], [{ spirit_drop: 2 }, 'spirit_stone', .85], [{ grudge_shard: 2 }, 'dark_crystal', .80],
].map(([need, out, rate]) => ({ need, out, rate }));
// 鍛冶
export const SMITH = [
  [{ copper_ore: 2 }, 'copper_sword', .90, 20], [{ copper_ore: 3 }, 'chainmail', .85, 40], [{ iron_ore: 2 }, 'iron_sword', .85, 80], [{ iron_ore: 3 }, 'iron_armor', .80, 150], [{ iron_ore: 2, copper_ore: 1 }, 'steel_sword', .80, 150], [{ mithril_ore: 2 }, 'mithril_sword', .70, 300], [{ mithril_ore: 3 }, 'mithril_armor', .65, 500], [{ dragon_scale: 1, mithril_ore: 2 }, 'legendary_sword', .40, 1000], [{ orichalcum: 2, dragon_scale: 1 }, 'orichalcum_sword', .35, 2000], [{ orichalcum: 3 }, 'orichalcum_armor', .30, 3000], [{ cursed_bone: 3 }, 'cursed_sword', .60, 400], [{ cursed_bone: 4 }, 'cursed_armor', .55, 600], [{ phantom_cloth: 3, dark_crystal: 1 }, 'phantom_blade', .40, 1500], [{ phantom_cloth: 4 }, 'phantom_armor', .35, 2000],
].map(([need, out, rate, fee]) => ({ need, out, rate, fee }));
export const RARE = { chance: .08, weapon: [['power_strike', 3], ['twin_strike', 2], ['fireball', 2], ['thunder', 1]], armor: [['iron_wall', 3], ['divine_shield', 1], ['magic_barrier', 2]] };
// 第一試合から順に、続けて一度も負けずに勝ちぬく。無職でやりとげると、勇者への道がひらく。無職の挑戦には、相手が本気で来る。up と hp は、力と体力の倍率(第一試合の値から、第十五試合の値へ、少しずつ上がる)。bare と bhp は、無職が挑んだときの値
// 十五人は、職ごとに一人ずつ。x は転職場にない職。k は階層の基準に対する倍率 [体力, 攻撃, 防御, 魔攻, 魔防, 速さ]。姿と戦い方は arena.js
export const ARENA = { fee: 100, up0: 1.2, up1: 1.9, hp0: 1, hp1: 1.15, bare0: 3, bare1: 3.25, bhp0: 1.8, bhp1: 2.7, prize: { 5: 'hp_ring', 10: 'dragon_amulet', 15: 'legendary_sword' }, foes: [
  { job: '戦士', name: 'ブラム', lv: 15, icon: 'sword', k: [1, .9, 1, .6, .8, 1], hint: 'まっすぐな剣。よけて、斬りかえす。', say: 'よろしく頼む! 正面から行く!' },
  { job: '盗賊', name: 'ニケ', lv: 16, icon: 'dagger', k: [.75, 1, .75, .6, .85, 1.5], hint: '速くて、しつこい。体は、もろい。', say: '財布、いま、どっちのポケット?' },
  { job: '魔法使い', name: 'ポルカ', lv: 17, icon: 'staff', k: [.7, .6, .65, 1.1, 1.2, .9], hint: '離れて撃ってくる。近づけば、もろい。', say: '近くは、いや。そこで、止まって。' },
  { job: '僧侶', name: 'オルト', lv: 18, icon: 'staff', k: [.85, .7, .9, .95, 1.2, .8], hint: '傷をなおす。すこしずつ削っても、終わらない。', say: 'どうか、けがの少ない試合に。' },
  { job: '狩人', name: 'ヤナ', lv: 19, icon: 'bow', x: 1, k: [.8, .85, .75, .6, .9, 1.3], hint: '遠くから射つ。走って、間をつめる。', say: '矢は、三本。…足りるかな。' },
  { job: '騎士', name: 'ガルド', lv: 20, icon: 'heavy', k: [.8, 1, 1.9, .5, .6, .6], resist: 'p', hint: '鎧が厚い。刃は、ほとんど通らない。', say: '剣か。…剣では、無理だ。' },
  { job: '格闘家', name: 'ロウ', lv: 21, icon: 'punch', x: 1, k: [1.15, 1, .95, .4, .55, 1.3], hint: '休まず打ってくる。魔法には、うとい。', say: '武器? 忘れてきた。' },
  { job: '忍者', name: 'シノ', lv: 22, icon: 'dagger', k: [.8, 1.05, .8, .6, .9, 1.6], hint: '消えて、うしろに立つ。', say: 'うしろだ。' },
  { job: '魔導士', name: 'ヴェラ', lv: 23, icon: 'staff', k: [.75, .5, .65, 1.1, 1.4, .8], hint: '大きな魔法がつづく。魔防のない者から、倒れる。', say: '燃えるのと、凍るのと、どちらがお好き?' },
  { job: '賢者', name: 'クレオ', lv: 24, icon: 'staff', k: [.8, .5, .85, 1.12, 1.7, .9], resist: 'm', hint: '魔法が効きにくい。そのうえ、傷をなおす。', say: 'きみの次の手は、三つ。どれも、見た。' },
  { job: 'ルーンナイト', name: 'テオ', lv: 25, icon: 'sword', k: [.95, 1.05, .85, .8, 1.7, .9], resist: 'm', hint: '魔法をはじく剣。間合いの外からも、斬ってくる。', say: 'この符は、ぜんぶ、自分で書いた。' },
  { job: '狂戦士', name: 'バルガ', lv: 26, icon: 'heavy', x: 1, k: [1.25, 1, .55, .4, .55, 1.1], hint: '傷つくほど、速く、重くなる。守りは捨てている。', say: 'もっと斬れ。目が、さめる。' },
  { job: '聖騎士', name: 'セレス', lv: 27, icon: 'sword', k: [.95, 1, 1.15, .9, 1.15, .8], hint: '構えているときに斬ると、斬りかえされる。', say: '斬りかかるなら、よく見てから。' },
  { job: 'アサシン', name: 'レン', lv: 28, icon: 'dagger', x: 1, k: [.6, 1.05, .6, .8, .8, 1.9], hint: '一撃が、とても重い。体は、だれよりもろい。', say: '合図は、もう、鳴ったよ。' },
  { job: '剣闘士', name: '闘技場王ゴドー', lv: 30, icon: 'sword', x: 1, k: [.98, 1.03, 1, 1.15, 1, 1], hint: '剣も、魔法も使う。ここまでの十四人を、ぜんぶ見てきた。', say: '十四人、見せてもらった。…おれの番だ。' },
] };

export const AREAS = {
  grassland: { name: '草原', lv: [1, 15] }, mountain: { name: '山道', lv: [11, 20] }, mine: { name: '鉱山', lv: [21, 30], dungeon: 1 }, lost_forest: { name: '迷いの森', lv: [16, 25] }, demon_forest: { name: '魔の森', lv: [26, 30] }, wasteland: { name: '荒野の道', lv: [15, 25] }, old_castle: { name: '古城', lv: [21, 25], dungeon: 1 }, old_castle_hidden: { name: '古城・深層', lv: [25, 35], dungeon: 1 }, last_dungeon: { name: '終頁の塔', lv: [25, 35], dungeon: 1 },
};
// 魔物: [種, 名, 出る場所, 最低, 最高, 得意技, 落とす物, 耐性]
export const MONSTERS = {};
for (const [id, name, area, lo, hi, special, drops, resist] of [
  ['slime', 'スライム', 'grassland', 1, 3], ['kobold', 'コボルト', 'grassland', 1, 4, 0, 0, 'p'], ['beetle', '大カブト', 'grassland', 2, 5, 0, 0, 'p'], ['wolf', '狼', 'grassland', 3, 6], ['orc', 'オーク', 'grassland', 5, 9, 0, 0, 'p'], ['goblin', 'ゴブリン', 'grassland', 5, 8, 0, 0, 'm'], ['snake', '大蛇', 'grassland', 7, 11, 0, 0, 'm'], ['bandit', 'バンディット', 'grassland', 8, 12], ['lizardman', 'リザードマン', 'grassland', 10, 13, 0, 0, 'p'], ['harpy', 'ハーピー', 'grassland', 11, 14, 0, 0, 'm'], ['troll', 'トロール', 'grassland', 13, 15, 0, 0, 'p'], ['griffon', 'グリフォン', 'grassland', 14, 15],
  ['rock_golem', 'ロックゴーレム', 'mountain', 11, 15, 0, { copper_ore: .30 }, 'p'], ['cockatrice', 'コカトリス', 'mountain', 11, 14, 0, 0, 'm'], ['gargoyle', 'ガーゴイル', 'mountain', 12, 16, 0, 0, 'p'], ['wyvern', 'ワイバーン', 'mountain', 14, 18], ['manticore', 'マンティコア', 'mountain', 16, 20, 0, 0, 'm'], ['bandit_chief', '山賊頭', 'mountain', 17, 20, 0, { iron_ore: .25 }, 'p'],
  ['skeleton', 'スケルトン', 'mine', 21, 24, 0, { copper_ore: .30 }, 'm'], ['dark_knight', 'ダークナイト', 'mine', 21, 25, 0, { iron_ore: .25 }, 'p'], ['mimic', 'ミミック', 'mine', 22, 26, 0, { iron_ore: .30 }, 'p'], ['demon', 'デーモン', 'mine', 24, 28, 0, { mithril_ore: .12 }, 'm'], ['cerberus', 'ケルベロス', 'mine', 25, 29, 0, { mithril_ore: .15 }], ['dragon_zombie', 'ドラゴンゾンビ', 'mine', 27, 29, 0, { mithril_ore: .20 }],
  ['treant', 'トレント', 'lost_forest', 16, 19, 0, { world_branch: .05 }, 'p'], ['fairy', 'フェアリー', 'lost_forest', 17, 20, 0, { spirit_stone: .08 }, 'm'], ['dark_elf', 'ダークエルフ', 'lost_forest', 18, 22, 0, 0, 'm'], ['unicorn', 'ユニコーン', 'lost_forest', 20, 23, 0, { spirit_stone: .10 }, 'm'], ['ogre', 'オーガ', 'lost_forest', 22, 25, 0, 0, 'p'], ['chimera', 'キメラ', 'lost_forest', 23, 25],
  ['demon_lord', 'デーモンロード', 'demon_forest', 26, 28, 0, { dark_crystal: .15 }], ['vampire', 'ヴァンパイア', 'demon_forest', 27, 29, 0, { dark_crystal: .15, spirit_stone: .08 }, 'm'], ['lich', 'リッチ', 'demon_forest', 28, 30, 0, { dark_crystal: .20, spirit_stone: .10 }, 'm'], ['dark_dragon', 'ダークドラゴン', 'demon_forest', 29, 30, 'fireball', { dark_crystal: .15 }, 'p'], ['fallen_angel', '堕天使', 'demon_forest', 28, 30, 0, { spirit_stone: .15, dark_crystal: .10 }, 'm'],
  ['sandworm', 'サンドワーム', 'wasteland', 11, 15], ['scorpion', 'スコーピオン', 'wasteland', 12, 16], ['death_crow', 'デスクロウ', 'wasteland', 14, 18, 0, 0, 'm'], ['sand_golem', 'サンドゴーレム', 'wasteland', 16, 20, 0, { iron_ore: .20 }, 'p'], ['basilisk', 'バジリスク', 'wasteland', 18, 22, 0, 0, 'm'], ['death_knight', 'デスナイト', 'wasteland', 20, 25, 0, 0, 'p'], ['sand_dragon', 'サンドドラゴン', 'wasteland', 22, 25, 'fireball'],
  ['living_armor', 'リビングアーマー', 'old_castle', 21, 23, 0, { iron_ore: .20, cursed_bone: .08 }, 'p'], ['ghost', 'ゴースト', 'old_castle', 21, 23, 0, { cursed_bone: .10 }, 'm'], ['dullahan', 'デュラハン', 'old_castle', 22, 24, 0, { cursed_bone: .12 }, 'p'], ['vampire_lord', 'ヴァンパイアロード', 'old_castle', 23, 25, 0, { dark_crystal: .10, cursed_bone: .10 }, 'm'], ['necromancer', '死霊術師', 'old_castle', 24, 25, 'blizzard', { cursed_bone: .15 }, 'm'],
  ['phantom', 'ファントム', 'old_castle_hidden', 25, 28, 0, { phantom_cloth: .10 }, 'm'], ['death_lord', 'デスロード', 'old_castle_hidden', 27, 30, 0, { dark_crystal: .20, phantom_cloth: .08 }, 'm'], ['ancient_knight', 'エンシェントナイト', 'old_castle_hidden', 29, 32, 'power_strike', { phantom_cloth: .12 }, 'p'], ['legend_mage', '伝説の魔術師', 'old_castle_hidden', 30, 34, 'meteor', { phantom_cloth: .15, spirit_stone: .10 }, 'm'], ['fallen_knight', '堕落の騎士', 'old_castle_hidden', 32, 35, 'devastating_blow', { phantom_cloth: .12, dark_crystal: .15 }, 'p'],
  ['chaos_knight', 'カオスナイト', 'last_dungeon', 25, 28, 0, { orichalcum: .05 }, 'p'], ['behemoth', 'ベヒーモス', 'last_dungeon', 27, 30, 0, { orichalcum: .06 }, 'p'], ['king_cerberus', 'キングケルベロス', 'last_dungeon', 28, 31, 0, { orichalcum: .08 }], ['arch_demon', 'アークデーモン', 'last_dungeon', 30, 33, 'thunder', { dark_crystal: .25, orichalcum: .10 }, 'm'], ['chaos_dragon', '混沌竜', 'last_dungeon', 32, 35, 'fireball', { dragon_scale: .10, orichalcum: .12 }],
]) MONSTERS[id] = { id, name, area, lo, hi, special: special || null, drops: drops || {}, resist: resist || null };

// ボス: 原作の能力値をもとに、体力を実時間の戦いに合わせて増やしたもの。out は与える痛手の倍率(実時間では手数が多いぶん、一撃を軽くする)
export const BOSSES = {
  boss_beast: { name: '凶暴な魔物', lv: 9, hp: 620, out: 1.05, atk: 24, def: 12, matk: 12, mdef: 12, spd: 18, resist: null, drops: { hi_herb: 1 }, gold: 60 },
  boss_bandit: { name: '盗賊団の頭 ザンバ', lv: 13, hp: 1500, out: 1, atk: 40, def: 24, matk: 20, mdef: 20, spd: 26, resist: 'p', drops: { iron_ore: 1 }, gold: 300, exp: 120 },
  boss_gate: { name: '関守', lv: 16, hp: 3000, out: 1, atk: 80, def: 420, matk: 60, mdef: 44, spd: 14, resist: 'p', drops: { iron_ore: 2 }, title: '山道を開いた者', gold: 420, exp: 180 },
  boss_dragon: { name: 'ドラゴン', lv: 30, hp: 9800, out: .95, atk: 230, def: 180, matk: 205, mdef: 150, spd: 50, resist: null, special: 'fireball', drops: { dragon_scale: 1 }, title: 'ドラゴンスレイヤー', gold: 900, exp: 400 },
  boss_laurel: { name: '堕ちたエルフ王 ラウレル', lv: 30, hp: 14500, out: .8, atk: 165, def: 150, matk: 278, mdef: 215, spd: 65, resist: 'm', special: 'blizzard', drops: { spirit_stone: 1, dark_crystal: 1 }, title: 'エルフの救世主', gold: 900, exp: 400 },
  boss_heath: { name: '古城の主 ヒース', lv: 25, hp: 16500, out: .85, atk: 335, def: 285, matk: 160, mdef: 130, spd: 50, resist: 'p', special: 'power_strike', drops: { dark_crystal: 1 }, title: '古城の解放者', gold: 750, exp: 350 },
  boss_majin: { name: '魔神', lv: 35, hp: 17000, out: .85, atk: 285, def: 245, matk: 235, mdef: 185, spd: 75, resist: null, special: 'meteor', drops: {}, title: '世界の救世主', gold: 1050, exp: 500 },
  boss_sion: { name: 'シオン', lv: 35, hp: 16000, out: .85, atk: 360, def: 260, matk: 250, mdef: 180, spd: 85, resist: null, drops: {}, gold: 0, exp: 0 },
  hero_aaaa: { name: 'ああああ', lv: 35, hp: 7400, out: .75, atk: 150, def: 110, matk: 70, mdef: 150, spd: 80, resist: null, drops: { phantom_cloth: 1 }, gold: 800, exp: 200, job: 'warrior' }, hero_mochiko: { name: 'もちこ', lv: 35, hp: 6400, out: .66, atk: 90, def: 90, matk: 150, mdef: 170, spd: 80, resist: 'm', drops: { spirit_stone: 1 }, gold: 800, exp: 200, job: 'priest' }, hero_kuro: { name: 'クロ', lv: 35, hp: 6200, out: .75, atk: 165, def: 90, matk: 60, mdef: 130, spd: 110, resist: null, drops: { phantom_cloth: 1 }, gold: 800, exp: 200, job: 'ninja' }, hero_max: { name: 'MAX', lv: 35, hp: 8600, out: .76, atk: 172, def: 130, matk: 100, mdef: 150, spd: 95, resist: 'p', drops: { orichalcum: 1 }, title: '真の勇者', gold: 1500, exp: 300, job: 'knight' },
};
