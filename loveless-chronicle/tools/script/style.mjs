// 台詞の長さと拍子を数える。線は docs/style.md の「数えて止める決まり」。よい台詞かどうかは決めない
export const LONG = 60;
// 一文の字数 / 20字以上の文 / ぶつ切り(二文以上で、一文が平均10字以下) / 一文だけ・ちょうど二文・15字までの台詞 / 長さのばらつき / 理由を足す台詞
// [数, 台本ぜんたいの線, 30行以上の章の線, 1=以上 -1=以下, 名]
const ZI = v => +v.toFixed(1) + '字', RULES = [
  ['per', 12.3, 12.3, 1, '一文の平均', ZI], ['long', .17, .17, 1, '20字以上の文'], ['choppy', .18, .18, -1, 'ぶつ切りの台詞'],
  ['one', .44, .33, 1, '一文だけの台詞'], ['two', .5, .62, -1, 'ちょうど二文の台詞'], ['short', .08, .04, 1, '15字までの台詞'], ['sd', 9.5, 8, 1, '長さのばらつき', ZI], ['why', .3, .38, -1, '理由を足す台詞'],
];
const pct = v => Math.round(v * 100) + '%', mean = a => a.reduce((x, y) => x + y, 0) / (a.length || 1);
export const size = t => [...t.replace(/\{[^{}]+\}/g, '名前名前')].length;
const parts = t => t.split(/[。?!]+/).map(s => s.replace(/^[\s…「]+|[\s…」]+$/g, '')).filter(Boolean).map(size);
export function count(T) {
  const P = T.map(parts).filter(p => p.length), S = P.flat(), L = T.map(size), m = mean(L), of = f => P.filter(f).length / (P.length || 1);
  return { n: T.length, per: mean(S), long: S.filter(x => x >= 20).length / (S.length || 1), choppy: of(p => p.length > 1 && mean(p) <= 10), one: of(p => p.length === 1), two: of(p => p.length === 2), short: L.filter(x => x <= 15).length / (L.length || 1), sd: Math.sqrt(mean(L.map(x => (x - m) ** 2))), why: T.filter(t => /(から|ので|けど|のに|が)[ねよなさ]?[、。?!]/.test(t)).length / (T.length || 1) };
}
const show = (c, [k, , , , , f = pct]) => f(c[k]);
export const table = c => RULES.map(r => `${r[4]} ${show(c, r)}`).join(' / ');
// 台本ぜんたいと、30行以上の章を見る。外れた所を、文にして返す
export function check(D) {
  const out = [], say = D.lines.filter(l => l.k === 'say'), look = (n, L, i) => { const c = count(L.map(l => l.t)); for (const r of RULES) if (r[3] * (c[r[0]] - r[i]) < 0) out.push(`${n}: ${r[4]} ${show(c, r)}(線は ${(r[5] || pct)(r[i])}${r[3] > 0 ? '以上' : '以下'})`); };
  look('ぜんたい', say, 1); for (const g of D.groups) { const L = say.filter(l => l.s.startsWith(g.id + '.')); if (L.length >= 30) look(g.title, L, 2); }
  let run = 0, who = ''; for (const l of D.lines) {
    run = l.k === 'say' && l.n === who ? run + 1 : 1; who = l.k === 'say' && !l.c ? l.n : ''; if (run > 3) out.push(`${l.n}の台詞が三つより多く続く: ${l.t}`);
    if (l.k === 'act') continue; if (size(l.t) > LONG) out.push(`長すぎる(${size(l.t)}字): ${l.t}`);
    if (/…/.test(l.t)) out.push(`「…」: ${l.t}`); if (l.k === 'say' && !/[。?!]$/.test(l.t)) out.push(`文が終わっていない: ${l.t}`); if (/、(これ|それ|あれ)[。?!]/.test(l.t)) out.push(`「これ」で終わる: ${l.t}`);
  }
  return out;
}
