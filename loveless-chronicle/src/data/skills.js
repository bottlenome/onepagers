// 技の表。power・cost・効果は原作のまま、当たり方(form)と待ち時間(cd)を実時間の戦いに合わせて加えた
// form: arc 前方の弧 / ring 自分の周り / dash 突き抜ける / shot 飛ぶ / area 狙った地点 / beam 前方まっすぐ / cone 吐息 / self 自分や仲間へ
const P = 'physical', M = 'magical', H = 'hybrid';
export const SKILLS = {
  // 武器の技
  slash: { name: '斬撃', type: P, power: 1.5, cost: 3, cd: 4, desc: '剣で力強く斬りつける。', act: 'side', form: 'arc', reach: 3.6, arc: 170, fx: 'crescent' },
  magic_bolt: { name: '魔弾', type: M, power: 1.5, cost: 5, cd: 4, desc: '魔力の弾を三つ放つ。', act: 'cast', form: 'shot', n: 3, home: 1, elem: 'arcane', split: 1 },
  quick_stab: { name: '急所突き', type: P, power: 1.3, cost: 2, cd: 3.5, crit: .3, desc: '急所を狙って突く。会心が出やすい。', act: 'dash', form: 'dash', len: 5, width: 1.5 },
  arrow_rain: { name: '矢の雨', type: P, power: 1.4, cost: 4, cd: 6, desc: '空へ放った矢が、狙った場所に降り注ぐ。', act: 'rain', form: 'area', radius: 3.4, hits: 7, dur: 1.3, delay: .5, fx: 'arrows', split: 1 },
  // 防具の技
  guard: { name: 'ガード', type: 'buff', effect: 'guard', cost: 0, cd: 9, dur: 3, desc: '3秒間、受けるダメージが半分になる。', act: 'buff', form: 'self' },
  evasion: { name: '回避姿勢', type: 'buff', effect: 'evade', cost: 0, cd: 12, dur: 7, n: 2, desc: '次の攻撃を2回まで、ひとりでにかわす。', act: 'buff', form: 'self' },
  magic_barrier: { name: '魔法障壁', type: 'buff', effect: 'mbarrier', cost: 8, cd: 16, dur: 12, desc: '12秒間、魔法のダメージが半分になる。', act: 'buff', form: 'self' },
  // 飾りの技
  power_charge: { name: '力溜め', type: 'buff', effect: 'atkup', cost: 0, cd: 14, dur: 10, desc: '次の武器の技が2倍になる。', act: 'buff', form: 'self' },
  protect: { name: '守護', type: 'buff', effect: 'defup', cost: 0, cd: 20, dur: 12, desc: '12秒間、防御が1.5倍になる。', act: 'buff', form: 'self' },
  focus: { name: '精神集中', type: 'buff', effect: 'matkup', cost: 0, cd: 14, dur: 10, desc: '次の魔法が2倍になる。', act: 'buff', form: 'self' },
  gale: { name: '疾風', type: P, power: 1.2, cost: 2, cd: 4, desc: '風のように踏みこむ素早い一撃。', act: 'dash', form: 'dash', len: 6.5, width: 1.4, elem: 'wind' },
  vitality: { name: '生命力', type: 'heal', power: .2, cost: 0, cd: 24, desc: 'HPを20%回復する。', act: 'pray', form: 'self' },
  dragon_breath: { name: '竜の息吹', type: M, power: 2.0, cost: 15, cd: 9, desc: '竜の炎で前方を焼き尽くす。', act: 'cast', form: 'cone', reach: 8, arc: 60, hits: 4, dur: .7, elem: 'fire', split: 1 },
  // 騎士
  shield_bash: { name: 'シールドバッシュ', type: P, power: 1.5, cost: 5, cd: 6, brk: 3, desc: '体ごとぶつかり、相手の体勢を大きく崩す。', act: 'bash', form: 'dash', len: 3.2, width: 1.8 },
  power_strike: { name: 'パワーストライク', type: P, power: 2.0, cost: 8, cd: 7, brk: 1.5, desc: '跳び上がり、渾身の一撃を叩きつける。', act: 'leap', form: 'area', at: 1.7, radius: 3, fx: 'slam' },
  iron_wall: { name: '鉄壁', type: 'buff', effect: 'ironwall', cost: 10, cd: 26, dur: 14, taunt: 1, desc: '14秒間、防御が2倍。敵の目を引きつける。', act: 'buff', form: 'self' },
  devastating_blow: { name: '壊滅撃', type: P, power: 3.0, cost: 15, cd: 14, brk: 2, desc: '大地に剣を突き立て、地割れを走らせる。', act: 'plant', form: 'beam', len: 12, width: 2.8, fx: 'quake' },
  // 魔導士
  fireball: { name: 'ファイアボール', type: M, power: 2.0, cost: 8, cd: 4, desc: '炎の玉が当たった場所で弾ける。', act: 'cast', form: 'shot', n: 1, radius: 2.8, elem: 'fire' },
  blizzard: { name: 'ブリザード', type: M, power: 2.0, cost: 12, cd: 9, slow: 1, desc: '氷の嵐を起こし、動きを鈍らせる。', act: 'castup', form: 'area', radius: 4.6, hits: 5, dur: 2.0, delay: .15, elem: 'ice', split: 1 },
  thunder: { name: 'サンダー', type: M, power: 2.5, cost: 15, cd: 8, brk: 1.4, desc: '狙った敵に雷を落とす。', act: 'castup', form: 'area', radius: 2.4, delay: .12, elem: 'thunder' },
  meteor: { name: 'メテオ', type: M, power: 4.0, cost: 30, cd: 24, brk: 2, desc: '隕石を降らせる。', act: 'chant', form: 'area', radius: 6.5, delay: 1.0, elem: 'meteor' },
  // 聖騎士
  holy_light: { name: 'ホーリーライト', type: 'heal', power: .3, cost: 8, cd: 11, party: 1, desc: '聖なる光で、味方全員のHPを30%回復する。', act: 'pray', form: 'self' },
  divine_shield: { name: '聖なる盾', type: 'buff', effect: 'invincible', cost: 12, cd: 22, dur: 14, desc: '一度だけ、どんな攻撃も打ち消す。', act: 'buff', form: 'self' },
  judgment: { name: 'ジャッジメント', type: H, power: 2.0, cost: 20, cd: 10, desc: '光の柱を落とす。', act: 'castup', form: 'area', radius: 3.4, delay: .25, elem: 'light' },
  sacred_blade: { name: '聖剣', type: H, power: 3.0, cost: 25, cd: 16, brk: 1.6, desc: '光の刃をまっすぐに振り下ろす。', act: 'sword4', form: 'beam', len: 13, width: 2.6, elem: 'light', fx: 'blade' },
  // 忍者
  shadow_strike: { name: '影斬り', type: P, power: 1.5, cost: 5, cd: 5, desc: '影にもぐり、敵の背後から斬りつける。', act: 'dagger3', form: 'blink', reach: 3, arc: 140, elem: 'dark' },
  smoke_bomb: { name: '煙幕', type: 'buff', effect: 'smoke', cost: 10, cd: 20, dur: 6, desc: '6秒間、敵の攻撃をほとんどかわす。', act: 'throw', form: 'self' },
  twin_strike: { name: '二刀流', type: P, power: 1.2, cost: 12, cd: 7, hits: 5, total: 2.4, desc: '目にもとまらぬ連撃。', act: 'flurry', form: 'arc', reach: 3, arc: 130 },
  fatal_blow: { name: '必殺', type: P, power: 4.0, cost: 20, cd: 18, crit: .5, desc: '一撃必殺を狙う。会心の率50%。', act: 'dash', form: 'dash', len: 8, width: 1.8, elem: 'dark', fx: 'fatal' },
  // 賢者
  heal: { name: 'ヒール', type: 'heal', power: .5, cost: 10, cd: 12, party: 1, desc: '味方全員のHPを大きく回復する。', act: 'pray', form: 'self' },
  fire: { name: 'ファイア', type: M, power: 1.8, cost: 6, cd: 3.5, desc: '足もとから炎を噴き上げる。', act: 'cast', form: 'area', radius: 2.4, delay: .18, elem: 'fire' },
  ice: { name: 'アイス', type: M, power: 2.0, cost: 10, cd: 6, slow: 1, desc: '氷の槍が地を走る。', act: 'cast', form: 'beam', len: 10, width: 2.4, elem: 'ice' },
  holy: { name: 'ホーリー', type: M, power: 3.5, cost: 25, cd: 18, healPct: .3, desc: '聖なる光で敵を撃ち、味方のHPを30%回復する。', act: 'chant', form: 'area', radius: 5.2, delay: .4, elem: 'light' },
  // ルーンナイト
  rune_slash: { name: 'ルーンスラッシュ', type: P, power: 1.5, cost: 4, cd: 4, desc: '符術をまとった斬撃を飛ばす。', act: 'side', form: 'shot', n: 1, wave: 1, pierce: 1, elem: 'rune' },
  rune_ward: { name: 'ルーンウォード', type: 'buff', effect: 'mbarrier', cost: 5, cd: 14, dur: 14, desc: '14秒間、魔法のダメージが半分になる符を展開する。', act: 'buff', form: 'self', elem: 'rune' },
  rune_strike: { name: 'ルーンストライク', type: P, power: 2.5, cost: 12, cd: 8, brk: 1.4, desc: '符で強化した一撃で突き抜ける。', act: 'dash', form: 'dash', len: 7, width: 2, elem: 'rune' },
  rune_burst: { name: 'ルーンバースト', type: P, power: 3.5, cost: 20, cd: 16, brk: 1.6, desc: '最大出力の符が、周りをすべて斬り払う。', act: 'spin', form: 'ring', radius: 5, elem: 'rune' },
  // 勇者
  dawn_slash: { name: '夜明け', type: H, power: 1.8, cost: 6, cd: 4.5, desc: '光の斬撃を飛ばす。攻撃と魔攻の、両方で斬る。', act: 'side', form: 'shot', n: 1, wave: 1, pierce: 1, elem: 'light' },
  rally: { name: '立て直し', type: 'heal', power: .35, cost: 12, cd: 14, party: 1, desc: '味方全員のHPを35%回復する。', act: 'pray', form: 'self' },
  four_hands: { name: '四つの手', type: H, power: 1.2, cost: 14, cd: 8, hits: 4, total: 3.0, brk: 1.4, desc: 'だれかの手が重なるように、四度つづけて斬る。', act: 'flurry', form: 'arc', reach: 3.4, arc: 150, elem: 'light' },
  last_line: { name: 'さいごの一行', type: H, power: 4.0, cost: 28, cd: 20, brk: 2, desc: '長い光の刃を、まっすぐに振り下ろす。', act: 'sword4', form: 'beam', len: 14, width: 3, elem: 'light', fx: 'blade' },
};
// 枠に入れた技も、のびを傾ける。[能力, 1=少し 2=はっきり]
export const LEAN = { slash: ['atk', 1], magic_bolt: ['matk', 1], quick_stab: ['spd', 1], arrow_rain: ['spd', 1], guard: ['def', 1], evasion: ['spd', 1], magic_barrier: ['mdef', 1], power_charge: ['atk', 1], protect: ['def', 1], focus: ['matk', 1], gale: ['spd', 1], vitality: ['hp', 1], dragon_breath: ['matk', 1], shield_bash: ['def', 1], power_strike: ['atk', 1], iron_wall: ['def', 2], devastating_blow: ['atk', 2], fireball: ['matk', 1], blizzard: ['mdef', 1], thunder: ['matk', 2], meteor: ['matk', 2], holy_light: ['mdef', 1], divine_shield: ['hp', 1], judgment: ['matk', 2], sacred_blade: ['atk', 2], shadow_strike: ['spd', 1], smoke_bomb: ['spd', 1], twin_strike: ['atk', 2], fatal_blow: ['atk', 2], heal: ['mdef', 1], fire: ['matk', 1], ice: ['matk', 2], holy: ['mdef', 2], rune_slash: ['atk', 1], rune_ward: ['mdef', 1], rune_strike: ['atk', 2], rune_burst: ['mdef', 2], dawn_slash: ['atk', 1], rally: ['hp', 1], four_hands: ['atk', 2], last_line: ['matk', 2] };
export const LEAN_RATE = [0, .12, .22];
export const SKILL_OF = { sword: 'slash', staff: 'magic_bolt', dagger: 'quick_stab', bow: 'arrow_rain', heavy: 'guard', light: 'evasion', robe: 'magic_barrier', power: 'power_charge', guard_acc: 'protect', magic_acc: 'focus', speed: 'gale', hp_acc: 'vitality', dragon: 'dragon_breath' };
// 弓を持っているときの動き
export const BOW_ACT = { side: 'bow2', dash: 'bow2', leap: 'bow3', bash: 'bow2', plant: 'bow3', flurry: 'bow2', spin: 'rain', sword4: 'bow3', dagger3: 'bow2' };
// 通常攻撃のつなぎ: [動作, 威力, のび, 弧(度)]
export const COMBO = {
  sword: [['sword1', .92, 2.9, 130], ['sword2', .92, 2.9, 150], ['sword3', 1.05, 3.6, 60], ['sword4', 1.75, 3.4, 130]],
  dagger: [['dagger1', .55, 2.5, 120], ['dagger2', .55, 2.5, 120], ['dagger3', .62, 2.6, 90], ['dagger4', .60, 2.6, 110], ['dagger5', .72, 2.9, 240]],
  staff: [['staff1', .80, 0, 0], ['staff2', .80, 0, 0], ['staff3', 1.7, 0, 0]],
  bow: [['bow1', .95, 0, 0], ['bow2', .90, 0, 0], ['bow3', 1.8, 0, 0]],
  fist: [['fist1', .7, 2.1, 100]],
};
export const ULT = { sword: { name: '断章・銀の一筆', act: 'ultsword', power: 7.5 }, dagger: { name: '断章・影法師', act: 'ultdagger', power: 7.5 }, staff: { name: '断章・星落とし', act: 'ultstaff', power: 7.5 }, bow: { name: '断章・天を縫う矢', act: 'ultbow', power: 7.5 }, fist: { name: '渾身の一撃', act: 'fist1', power: 4 } };
