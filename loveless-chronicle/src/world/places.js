// 場所の表。座標は tools/bake/worlddata.py・docs/design.md と一致させること(test/places.mjs で検査)
export const TOWNS = {
  town1: { name: '始まりの町', c: [-470, 330], r: 66, music: 'town1', inn: 10, shops: ['town1_general'], fac: ['inn', 'shop', 'job', 'guild', 'train'], lv: 1 },
  porttown: { name: '港町', c: [70, 500], r: 84, also: [132, 610, 30], music: 'port', inn: 30, shops: ['port_weapon', 'port_armor', 'port_item'], fac: ['inn', 'shop', 'job', 'arena', 'guild', 'train'], lv: 10 },
  castle: { name: '城下町', c: [20, -40], r: 108, music: 'castle', inn: 100, shops: ['castle_item'], fac: ['inn', 'shop', 'bank', 'warehouse', 'tavern', 'shadow', 'train', 'guest'], lv: 15 },
  minetown: { name: '鉱山の町', c: [520, 300], r: 58, music: 'mountain', inn: 50, shops: ['mine_general'], fac: ['inn', 'shop', 'smith', 'train'], lv: 20 },
  elfvillage: { name: 'エルフの里', c: [-400, -390], r: 68, music: 'elf', inn: 70, shops: ['elf_weapon', 'elf_armor', 'elf_item'], fac: ['inn', 'shop', 'synth', 'enhance', 'train'], lv: 25 },
  lasttown: { name: '最後の街', c: [430, -440], r: 66, music: 'last', inn: 80, shops: ['last_weapon', 'last_armor', 'last_item'], fac: ['inn', 'shop', 'train'], lv: 25 },
};
export const SPOTS = {   // 町ではない名のある場所
  lilac: { name: 'リラの丘', c: [-545, 262], r: 24, safe: 1 }, farm: { name: '東の畑', c: [-396, 268], r: 26, safe: 1 }, camp: { name: '隊商の休み場', c: [-118, 388], r: 20, safe: 1 },
  minegate: { name: '鉱山の入口', c: [592, 345], r: 18, safe: 1, to: 'mine' }, demon: { name: '根の玉座', c: [-615, -640], r: 40, safe: 1 }, castlegate: { name: '古城', c: [545, -170], r: 40, safe: 1, to: 'oldcastle' }, towergate: { name: '終頁の塔', c: [610, -610], r: 52, safe: 1, to: 'tower' },
};
export const INNER = {
  mine: { name: '鉱山', gate: 'minegate', music: 'cave', area: 'mine' }, oldcastle: { name: '古城', gate: 'castlegate', music: 'oldcastle', area: 'old_castle' }, deep: { name: '古城・深層', gate: 'castlegate', music: 'deep', area: 'old_castle_hidden' }, tower: { name: '終頁の塔', gate: 'towergate', music: 'tower', area: 'last_dungeon' }, throne: { name: '玉座の間', gate: 'castle', music: 'castle', area: null },
};
// 迷宮の奥。手前の石(stone: 場所と向き / near: 石のそばの、着く所)に一度ふれれば、町の石から直接飛べる
// 物語で倒したあと(from)は、奥のボス(foe)が、その部屋で何度でも湧く。強さは物語のときと同じ。部屋に居たままでいい
export const LAIRS = {
  mine: { name: '鉱山の奥', gate: 'minegate', c: SPOTS.minegate.c, stone: [15.5, -13, -158, -1.4], near: [12.8, -13, -157, Math.PI], foe: 'boss_dragon', as: '竜の影', music: 'dragon', from: 'c3_dragon' },
  oldcastle: { name: '古城の奥', gate: 'castlegate', c: SPOTS.castlegate.c, stone: [4, 0, -79, -1], near: [0, 0, -79, Math.PI], foe: 'boss_heath', as: '古城の主の影', music: 'boss', from: 'c5_heath' },
  tower: { name: '終頁の塔の頂上', gate: 'towergate', c: SPOTS.towergate.c, stone: [-21, 38, 15.5, .8], near: [-18.6, 38, 17, 2.32], foe: 'boss_majin', as: '魔神の影', music: 'final1', from: 'c6_sion' },
};
export const ROADS = {
  R1: [[-470, 330], [-400, 330], [-330, 290], [-240, 320], [-150, 380], [-50, 430], [20, 475]], R2: [[80, 450], [100, 380], [70, 280], [100, 180], [60, 90], [20, 62]], R3: [[-330, 290], [-260, 185], [-165, 112], [-60, 86], [20, 62]], R4: [[130, 480], [220, 440], [300, 400], [365, 340], [440, 318], [485, 305]],
  R5: [[-85, -50], [-145, -140], [-220, -200], [-280, -290], [-350, -345]], R6: [[-440, -440], [-475, -490], [-530, -545], [-600, -620]], R7: [[125, -50], [185, -130], [260, -200], [330, -250], [372, -330], [410, -392]], R8: [[330, -250], [420, -212], [500, -178]], R9: [[465, -480], [510, -530], [570, -580]], R10: [[-486, 316], [-515, 300], [-528, 276], [-545, 262]], R11: [[545, 312], [570, 332], [592, 345]],
};
// 広野の「階層」。近い目印ほど強く効く
export const LEVELS = {
  grassland: [[-470, 330, 1], [-430, 380, 1], [-380, 300, 2], [-300, 300, 4], [-200, 350, 6], [-80, 420, 8], [30, 470, 10], [90, 400, 11], [80, 250, 13], [50, 90, 15], [-330, 190, 5], [-250, 100, 8], [-150, 0, 12], [-420, 60, 8], [-470, -60, 11], [200, 60, 15], [120, -260, 15], [-560, 180, 4]],
  mountain: [[170, 450, 11], [270, 420, 13], [370, 350, 16], [450, 300, 19], [520, 180, 20], [400, 480, 17], [560, 420, 20], [240, 300, 14]],
  lost_forest: [[-90, -130, 16], [-200, -220, 19], [-300, -310, 23], [-370, -360, 25], [-460, -250, 22], [-250, -120, 18], [-300, -450, 25], [-180, -420, 22]],
  demon_forest: [[-460, -470, 26], [-540, -560, 28], [-620, -640, 30], [-680, -520, 29], [-560, -460, 27]],
  wasteland: [[130, -130, 16], [240, -210, 18], [330, -260, 20], [380, -350, 23], [420, -410, 25], [480, -200, 21], [520, -520, 26], [620, -420, 26], [300, -420, 22], [560, -80, 22], [660, -240, 23]],
};
export const AREA_AIR = { grassland: 'grass', mountain: 'mount', lost_forest: 'forest', demon_forest: 'demon', wasteland: 'waste' };
export const AREA_MUSIC = { grassland: 'grass', mountain: 'mountain', lost_forest: 'forest', demon_forest: 'forest', wasteland: 'waste' };
export const AREA_AMB = { grassland: 'field', mountain: 'mountain', lost_forest: 'forest', demon_forest: 'dark_forest', wasteland: 'waste' };
// 花言葉。{w} は空白の一語
export const FLOWERS = {
  lilac: ['ライラック', '思い出', 'リラの丘', '#b79adf'], clover: ['シロツメクサ', '約束', '草原', '#f3f3ea'], dandelion: ['タンポポ', '{w}の神託、別離', '草原', '#f0c93c'], poppy: ['ヒナゲシ', 'いたわり、思いやり', '草原', '#e2604a'], forget: ['勿忘草', 'わたしを忘れないで、真実の{w}', '川辺', '#7fb0ea'], bellflower: ['桔梗', '変わらぬ{w}', '草原の丘', '#6a63c4'], hamayu: ['ハマユウ', 'どこか遠くへ', '港町の浜', '#f7f3ee'], sunflower: ['ヒマワリ', 'あなただけを見つめる', '城の南', '#f2b32c'], gentian: ['竜胆', '悲しんでいるあなたを{w}する', '鉱山', '#4a5fc8'], pink: ['撫子', '純{w}', '山道', '#ef8fb0'], nerine: ['ネリネ', 'また会う日を楽しみに', '迷いの森', '#f07a9a'], laurel: ['月桂樹', '死ぬまで変わらない', 'エルフの里', '#7fa04c'], myrtle: ['ギンバイカ', '{w}の囁き', '魔の森', '#fbf6ec'], cactus: ['サボテン', '枯れない{w}', '荒野', '#ef6fa0'], heather: ['ヒース', '孤独、博{w}', '古城の外', '#c98ac4'], snowdrop: ['スノードロップ', '希望、慰め', '最後の街', '#ffffff'], aster: ['紫苑', '君を忘れない', '終頁の塔', '#9a86d8'], zinnia: ['百日草', '遠い友を想う', '古城・深層', '#ee7f5a'],
};
export const FLOWER_AT = {   // 屋外で最初に見つかる場所 [x, z]
  lilac: [[-541, 268]], clover: [[-436, 356], [-410, 372], [-350, 262], [-300, 340], [-442, 299]], dandelion: [[-372, 340], [-262, 268], [-180, 410]], poppy: [[-290, 352], [-120, 330], [62, 330]], forget: [[-97, 241], [-138, 128], [-70, 366]], bellflower: [[-330, 150], [-236, 60], [150, 200]], hamayu: [[-4, 541], [148, 540]], sunflower: [[44, 104], [-22, 108], [78, 122]], pink: [[237, 449], [419, 346], [336, 388]], nerine: [[-206, -236], [-318, -262], [-262, -340]], laurel: [[-428, -352]], myrtle: [[-606, -664]], cactus: [[250, -166], [356, -300], [465, -265]], heather: [[518, -196], [562, -140]], snowdrop: [[404, -470], [452, -402]],
};
export const areaOf = b => { let k = 'grassland', m = b.grass; for (const [a, v] of [['mountain', b.mount], ['lost_forest', b.forest], ['demon_forest', b.demon], ['wasteland', b.waste]]) if (v > m) { m = v; k = a; } return k; };
export function levelAt(area, x, z) { let s = 0, w = 0; for (const [ax, az, l] of LEVELS[area]) { const d = Math.max(400, (x - ax) ** 2 + (z - az) ** 2), k = 1 / (d * d); s += l * k; w += k; } return Math.round(s / w); }
export const townAt = (x, z, m = 0) => { for (const id in TOWNS) { const t = TOWNS[id]; if (Math.hypot(x - t.c[0], z - t.c[1]) < t.r + m || (t.also && Math.hypot(x - t.also[0], z - t.also[1]) < t.also[2] + m)) return id; } return null; };
export const spotAt = (x, z, m = 0) => { for (const id in SPOTS) { const t = SPOTS[id]; if (Math.hypot(x - t.c[0], z - t.c[1]) < t.r + m) return id; } return null; };
