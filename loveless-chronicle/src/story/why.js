// 負けたわけを、リラがひとつだけ言う。数字は出さず、次に試すことへつなげる
// t: 戦いの覚え書き(src/game/combat.js の tally)。 job: 転職で道がひらけそうか
export function whyLost(boss, t, word = '剣') {
  if (!t) return null; const left = boss.hp / boss.maxHp, eff = t.raw ? t.out / t.raw : 1, mag = t.rawM > t.raw * .5;
  if (t.raw && eff < .2 && left > .1) return mag ? { text: '魔法が、散ってた。…からだごと、ぶつかっていく職の力が、いるのかも。', job: true } : { text: `${word}が、通ってなかった。…べつの職の力が、いるのかも。`, job: true };
  if (mag && boss.m?.resist === 'p' && t.phys > t.mag && left > .1) return { text: '魔法は、届いてた。…癒やしながら、立っていられる職なら、どうかな。', job: true };
  if (left < .15) return { text: 'あと、すこしだった。…もういっかいなら、届くかも。', job: false };
  if (t.last === 'sure') return { text: 'よけられない一撃だった。…受けきれるだけの力を、身体に、もっと積まないと。', job: true };
  if (t.mag > t.phys * 1.4) return { text: '魔法に、身体がもたなかったの。…魔法を受けられる育ちかた、ないかな。', job: true };
  if (t.phys > t.mag * 1.4) return { text: '一発が、重すぎたの。…守りの育つ職で、ひとめぐり、してみない?', job: true };
  return { text: 'まだ、力が足りないみたい。…もうひとめぐり、積んでから、来よう。', job: true };
}
