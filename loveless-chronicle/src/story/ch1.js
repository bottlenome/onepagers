// 第一章 始まりの町
import { COL, F } from '../gfx/fx.js';
import { heroSpec } from '../data/cast.js';
const STONE = '#b9b5ac';
export const statueSpec = p => { const s = heroSpec(p, { noWeapon: 1 }); return { ...s, gear: [], pal: { main: STONE, sub: '#a5a199', trim: '#c4c0b7', leather: '#a09c94', metal: '#c0bcb4', hair: '#b1ada5', skin: '#bdb9b0', glow: '#c4c0b7' }, iris: ['#8f8b84', '#b9b5ac'], lash: '#8a867f', blush: 0, stone: 1, shield: null }; };

export const ch1 = {
  // 丘の朝。石像が目をさます
  async wake(S, T) {
    const g = S.g, p = S.st.p; S.ui.fade(1, 0, 'paper'); g.env.hour = 6.2; await g.setAllies(['lila']); S.hold(); const h = g.hero; S.place('hero', ['lilac', 'statue_c']); h.body.group.visible = false; h.untouch = true; const st = await S.bring('statue', ['lilac', 'statue'], { spec: statueSpec(p), act: 'kneel', face: 'closed', name: '石像' }); h.place(st.pos.x, st.pos.z, st.yaw, st.pos.y);
    S.place('lila', ['lilac', 'path']); S.music('warm'); S.wide(['lilac', 'statue'], { dist: 15, yaw: 2.5, h: 4.5, orbit: .04, fov: 40 }); const come = S.walk('lila', ['lilac', 'statue_c'], { speed: 1.5 }); await S.fade(0, 2.2, 'paper'); await S.card('第一章', '始まりの町'); await S.wait(1.6);
    S.close('lila', { dist: 2.1, yaw: .5 }); await S.lines([['lila', 'おはよう。今日は、風が強いよ。', 'smile'], ['lila', '畑のハンスさんがね、カブが白くなったって騒いでたの。'], ['lila', 'カブはもともと白いのにね。', 'joy']]);
    await come; S.face('lila', 'statue'); S.two('lila', 'statue', { dist: 4.2 }); await S.lines([['lila', '…三年も話しかけてるとね。返事がなくても、平気になるんだよ。', 'soft'], ['lila', '平気、っていうのは、うそかも。', 'sad']]);
    S.act('lila', 'reach'); await S.wait(.5); S.sfx('stone_crack', 'statue'); S.shake(.25); S.close('statue', { dist: 1.5, yaw: .25, push: .2 }); await S.wait(.8); S.sfx('stone_crack', 'statue'); S.shake(.4); S.expr('lila', 'surprise'); await S.wait(.7);
    S.wide('statue', { dist: 5.2, yaw: .5 + st.yaw, h: 1.2 }); S.act('lila', 'shock'); S.sfx('restore', 'statue'); for (let i = 0; i < 4; i++) { g.fxs.burst(16, st.pos.x, st.pos.y + .3 + i * .4, st.pos.z, { col: [[.62, .6, .56], [.5, .48, .45]], frame: [F.shard, F.scrap], v0: 1.5, v1: 5, up: .1, l0: .7, l1: 1.5, s0: .06, s1: .2, grav: 9, vr: 7, spread: .5 }); } g.fxs.pillar(st.pos.x, st.pos.y, st.pos.z, 1.5, 9, { col: COL.lilac, life: 1.4 }); g.fxs.light(st.pos.x, st.pos.y + 1.2, st.pos.z, COL.lilac, 14, 1.4, 2.5); g.fxs.burst(30, st.pos.x, st.pos.y + 1, st.pos.z, { col: COL.lilac, frame: F.petal, v0: .8, v1: 3.4, l0: 1.6, l1: 3, s0: .05, s1: .1, drag: 1, vr: 3, flip: 1, dy: 1 });
    S.drop('statue'); h.body.group.visible = true; h.untouch = false; S.act('hero', 'kneel'); S.expr('hero', 'closed'); await S.wait(1.7); S.act('hero', 'getup'); S.expr('hero', 'neutral'); await S.wait(1.3); await S.walk('hero', S.v('lila', 1.25), { speed: 1.2 }); S.face('hero', 'lila'); S.face('lila', 'hero');
    S.close('lila', { dist: 1.35, yaw: .22 }); S.expr('lila', 'cry'); await S.wait(1.1); await S.say('lila', '…おかえりなさい。', { face: 'cry', nocam: 1 }); await S.wait(.9); await S.say('lila', 'あれ? わたし、なんで今…。', { face: 'worry', nocam: 1, act: 'think' });
    S.over('lila', 'hero'); const c = await S.choose(['「ただいま」', '「ここは?」', '(だまって、手を見る)']); S.st.flags.first = c; if (c === 0) await S.lines([['lila', 'えっ。', 'surprise'], ['lila', '…うん。なんでかな。それで合ってる気がする。', 'shy']]); else if (c === 1) await S.lines([['lila', 'えっと、丘。リラの木の丘。', 'smile'], ['lila', 'あ、わたしじゃなくて、木のほうの。', 'shy']]); else await S.lines([['lila', '指、ちゃんと五本ある? 石だったから、心配で。', 'worry'], ['lila', '…うん。そろってる。', 'smile']]);
    S.close('lila', { dist: 1.9, yaw: -.4 }); S.act('lila', 'read'); await S.lines([['lila', `${p.name}。${T.jobName(p)}。`, 'neutral'], ['lila', 'すごい。ちゃんと書けてる。', 'joy'], ['lila', 'この本ね、ふつうは何を書いても、字がすべって落ちちゃうの。', 'soft'], ['lila', 'あなたのことは、本が、覚えたいみたい。', 'smile']]); S.act('lila', null);
    await S.lines([['lila', 'わたしはリラ。記録係の、見習い。', 'smile', 'bowd'], ['lila', '町へ行こう。マルタさんに、朝ごはんをもうひとつ頼まなきゃ。', 'joy']]); S.wide(['lilac', 'view'], { dist: 8, h: 2.8, yaw: 3.4 }); S.sfx('wind_gust'); await S.wait(1.6); await S.tell('塔が見える。空の、いちばん高いところが、破れている。'); S.st.stones.includes('town1') || S.st.stones.push('town1');
  },
  async inn(S, T) {
    const g = S.g; S.party(['town1', 'inn_c']); S.music('town1'); S.two('hero', 'marta', { dist: 4.4 }); await S.lines([['marta', 'リラ、どこ行ってたの。スープが冷め…', 'worry'], ['marta', '…その人、どちらさん?', 'surprise'], ['lila', '丘の石像さん。', 'smile'], ['marta', '……。', 'neutral'], ['marta', '石像が、パンを三つ食べるのかい。', 'neutral', 'cross'], ['lila', 'まだ食べてないよ?', 'worry'], ['marta', '顔に書いてあるよ。食べる顔だ。', 'laugh', 'laugh']]);
    S.st.p.name && await S.say('marta', `${S.st.p.name}、だね。座りな。ここは誰でも、まず座る宿だ。`, { face: 'smile' }); await S.fade(1, .5); S.sfx('item_use'); await S.wait(.9); await S.fade(0, .6); S.over('hero', 'marta');
    await S.lines([['marta', 'ほんとに三つ食べたね。', 'laugh'], ['marta', 'さて。この町で暮らすなら、まずギルドで名前を書いてもらいな。', 'smile'], ['marta', '名前を書かれてない人間は、このごろ危ないんだ。', 'worry'], ['lila', '…白いところに、入っちゃうから?', 'sad'], ['marta', '朝から怖い話はなしだよ。ほら、行った行った。', 'smile', 'wave']]); T.heal();
    await S.tell('宿に泊まると、体力も魔力もすべて戻る。町では、いつでも休める。');
  },
  async guild(S, T) {
    const p = S.st.p; S.party(['town1', 'guild_c']); await S.lines([['karla', 'いらっしゃい、冒険者ギルドへ。登録ね? はい、ここに名前。', 'smile'], ['karla', '職業。得意な武器。あと、「プレイヤー名」。', 'neutral'], ['lila', 'プレイヤー名って、なに?', 'worry'], ['karla', 'さあ? 百年前の用紙をそのまま使ってるの。誰も意味を知らない欄。', 'neutral', 'shake'], ['karla', 'みんな、とりあえず線を引いて出すのよ。', 'smile']]);
    const c = await S.choose(['線を引く', '自分の名前を書く', '空けておく']); S.st.flags.playerField = c; if (c === 0) await S.say('karla', 'はい、いつも通り。', { face: 'smile' }); else if (c === 1) await S.lines([['karla', 'あら。書いた人、初めて見た。', 'surprise'], ['karla', '…なんだか、呼ばれるのを待ってるみたいな字ね。', 'soft']]); else await S.lines([['karla', '空けたまま? 几帳面なのか、いいかげんなのか。', 'neutral'], ['lila', 'そのうち、誰か来るかもしれないもんね。', 'smile']]);
    await S.lines([['karla', '最初の仕事。町の外の魔物を三体、やっつけてきて。', 'serious', 'point'], ['karla', '近くのスライムなら、足で踏んでも倒せるわ。私はいやだけど。', 'neutral'], ['lila', 'わたし、書く係だから。踏むのはお願いね。', 'smile']]);
  },
  async report(S, T) {
    S.party(['town1', 'guild_c']); await S.lines([['karla', 'おかえり。…早いわね。', 'surprise'], ['lila', 'すごかったよ。剣が、こう、ぶわって。', 'joy', 'cheer'], ['karla', '語彙は記録係として、もう少しがんばって。', 'smile'], ['karla', `はい、報酬。これであなたも正式な冒険者よ、${S.st.p.name}。`, 'smile']]); T.gold(120); T.give('herb', 3); T.give('magic_water', 1);
    await S.lines([['karla', 'そうだ。転職場のヨナばあさまが、あなたを呼んでる。', 'neutral'], ['karla', '「丘が軽くなった」って。…意味は聞かないで。いつもああなの。', 'neutral', 'shake']]);
  },
  async yona(S, T) {
    S.party(['town1', 'job_c']); S.music('sad'); S.close('yona', { yaw: .3 }); await S.lines([['yona', '来たかい。', 'neutral'], ['yona', 'どれ、手をお見せ。', 'neutral', 'reach']]); S.act('hero', 'reach'); await S.wait(.8); S.close('hero', { dist: 1.5, yaw: -.4 }); await S.lines([['yona', '…ほう。', 'surprise', null], ['yona', 'この体、彫り跡だらけだ。十や二十じゃきかないね。', 'serious'], ['lila', '彫り跡?', 'worry']]); S.act('hero', null); S.over('hero', 'yona');
    await S.lines([['yona', '転職というのはね。自分について書かれたことを、削る儀式だ。', 'neutral'], ['yona', '力だけを体に彫って、残りは忘れる。', 'neutral'], ['yona', '強くはなる。だが、何を忘れたかは、誰も教えてくれない。', 'sad'], ['lila', '…忘れたことも、忘れちゃうの?', 'sad'], ['yona', 'そうさ。だから、覚えていてくれる誰かがいる者は、幸いだよ。', 'soft']]);
    await S.wait(.6); S.close('yona', { dist: 1.3, yaw: .05 }); S.look('yona', null); await S.say('yona', '…そこの、おまえさんもね。', { face: 'soft', nocam: 1 }); await S.wait(.9); S.over('hero', 'lila'); await S.lines([['lila', 'ヨナさん、いまの、誰に言ったの?', 'worry'], ['yona', '歳を取ると、目がかすんでね。', 'closed']]); S.st.flags.jobOpen = 1; await S.tell('転職場がひらいた。下級職に転職するとレベルは1に戻り、のびた力の半分が身体に残る。');
    S.sfx('bell'); await S.wait(.5); await S.lines([['farmer', 'た、大変だ! 畑が、畑がっ――', 'shout'], ['farmer', '畑が、なくなっちまった!', 'pain']]);
  },
  // 東の畑。余白と、凶暴な魔物
  async field(S, T) {
    const g = S.g; S.party(['farm', 'npc1']); S.music('sad'); S.wide(['farm', 'blank_c'], { dist: 22, h: 8, yaw: 2.4, orbit: .03 }); S.sfx('blank'); await S.wait(2.2); await S.lines([['farmer', '朝は、確かにここにあったんだ。カブも、麦も、俺の鍬も。', { face: 'sad', nocam: 1 }], ['lila', '…色が、ない。', 'sad'], ['farmer', '変なんだよ。俺、なんでここを耕してたのか、思い出せねえんだ。', 'worry'], ['farmer', '親父の畑だ。それは覚えてる。だけど、だから何だって、思っちまう。', 'cry']]);
    S.close('lila', { yaw: .4 }); await S.lines([['lila', '理由がなくなると、白くなるんだよ。', 'sad'], ['lila', 'わかるの。なんでかは、わからないけど。', 'worry']]); S.sfx('mon_beast'); S.shake(.4); await S.wait(.6); S.act('lila', 'shock'); S.expr('lila', 'surprise');
    const b = await T.boss('boss_beast', ['farm', 'blank_c']); b.mode = 'idle'; S.close(b, { dist: 3.4, yaw: .35, h: .1 }); S.sfx('mon_beast', b); await S.wait(1.2); await S.lines([['farmer', 'ひっ…あ、あんなの、この辺にいるはずが――', 'surprise'], ['lila', `${S.st.p.name}、逃げよう! あれは、だめ!`, 'shout']]); S.close('hero', { dist: 1.6, yaw: .2, push: .25 }); S.expr('hero', 'serious'); await S.wait(.8); g.hero.body.setCombat(true); g.hero.body.sheath(false); S.sfx('swing_l', 'hero'); await S.wait(.7); await S.tell('考えるより早く、身体が剣をとっていた。'.replace('剣', T.weaponWord()));
    S.st.flags.beast = 1; g.keepArms = true; T.fight(b, { cheat: { dmg: 3.4, def: .22 }, auto: true, tip: 'auto', min: .0 });
  },
  async fieldAfter(S, T) {
    const g = S.g; g.keepArms = false; S.party(['farm', 'npc1']); S.music('warm'); S.two('hero', 'lila', { dist: 3.4 }); await S.lines([['lila', '…いまの、見てた?', 'surprise'], ['lila', 'わたしじゃなくて。あなたが、あなたを。', 'worry'], ['lila', 'びっくりした顔、してたから。', 'soft']]); S.act('hero', 'reach'); const c = await S.choose(['「勝手に、動いた」', '「知っている動きだった」', '(手のひらを見つめる)']); await S.say('lila', ['うん。でも、こわくはなかったよ。守ってくれる動きだった。', '忘れても、残ってるんだね。身体のほうに。', '…きれいな手。たくさん、握ってきた手だ。'][c], { face: 'soft' }); S.act('hero', null);
    S.walk('lila', ['farm', 'blank_c', 0, -9], { speed: 2.2 }); await S.wait(1.6); S.wide('lila', { dist: 7, yaw: 1.2, h: 1.8 }); S.act('lila', 'write'); await S.say('lila', 'ハンスさんのお父さんの話、して。なんでもいいから。', { nocam: 1 }); await S.lines([['farmer', 'あ、ああ。…いつも、麦の穂を一本くわえててな。', 'worry'], ['farmer', '俺が鍬を持てた日、黙って、頭に手を置いたんだ。', 'soft'], ['farmer', 'それだけだ。それだけなんだが…。', 'cry']]); S.sfx('brush', 'lila'); T.blank('farm', 7); S.sfx('restore'); S.wide(['farm', 'blank_c'], { dist: 24, h: 9, yaw: 2.4, orbit: .05 }); await S.wait(3.4);
    await S.lines([['farmer', '戻った…。カブが、白い!', 'joy'], ['lila', 'それは、もともとだよ。', 'joy'], ['farmer', 'ははっ。そうだ、そうだったな!', 'laugh', 'laugh']]); S.close('lila', { yaw: -.35 }); await S.lines([['lila', 'まんなかは、まだ白いまま。', 'sad'], ['lila', '書いても、最後のひとことが、出てこないの。', 'sad'], ['lila', 'ハンスさんが言いたかったの、なんていう言葉なんだろう。', 'worry']]); T.gold(80); await S.lines([['farmer', '町長に知らせてくる。あんたたちも来てくれ。', 'serious']]);
  },
  async mayor(S, T) {
    S.party(['town1', 'mayor_c']); S.music('town1'); await S.lines([['mayor', 'これで三件目だ。井戸、橋、そしてハンスの畑。', 'worry'], ['mayor', '港町に、イルマという転職官がいる。余白を調べているらしい。', 'neutral'], ['mayor', 'この手紙を届けてほしい。街道を東へ、半日だ。', 'serious']]); T.key('letter', '町長の手紙'); await S.lines([['lila', 'わたしも行く。', 'serious'], ['mayor', 'リラ、きみは――', 'surprise'], ['lila', '記録係だもん。書く人がいないと、白くなっちゃう。', 'serious'], ['mayor', '…マルタに言えるかい。', 'worry'], ['lila', '……いまから、言う。', 'shy']]);
  },
  async night(S, T) {
    const g = S.g; await S.fade(1, .8); g.env.hour = 21.5; S.st.hour = 21.5; S.music('warm'); await S.bring('marta', ['town1', 'marta_night'], { act: 'sit' }); g.hero.place(...T.xz(['town1', 'marta_night', -1.4, 1.2])); S.face('hero', 'marta', { now: 1 }); g.ally('lila').body.group.visible = false; S.two('hero', 'marta', { dist: 3.6, yaw: .3 }); await S.fade(0, 1.2);
    await S.lines([['marta', 'あの子なら、寝たよ。荷物を抱えたままね。', 'soft'], ['marta', '三年前だ。丘の木が、ひと房だけ花をつけた夜。', 'soft'], ['marta', '根元に、本を抱いて座ってた。名前も、何も、覚えてなかった。', 'sad'], ['marta', 'だから木の名前をもらったのさ。', 'smile']]); S.close('marta', { dist: 1.6, yaw: .3 }); await S.lines([['marta', '毎晩ね。あの子が寝たあと、毛布をかけ直すんだ。', 'soft'], ['marta', '夏でもだよ。暑いだろうに。おかしいだろう。', 'laugh'], ['marta', '…なんでかは、知らない。', 'sad']]); await S.wait(.8);
    const c = await S.choose(['「連れて帰る。必ず」', '「毛布は、任せて」', '(うなずく)']); await S.say('marta', ['…そうかい。じゃあ、約束だ。', 'ふふ。あんた、石像のわりに気が利くね。', '無口だねえ。でも、いいうなずき方だ。'][c], { face: 'smile' }); await S.say('marta', 'いってらっしゃい。二人ともね。', { face: 'soft' }); S.st.flags.marta = c; await S.fade(1, 1); g.ally('lila').body.group.visible = true; S.drop('marta'); g.env.hour = 7; S.st.hour = 7; S.st.day++; T.heal(); S.party(['town1', 'gate_e']); S.music('town1'); await T.reseat('marta'); S.two('hero', 'lila', { dist: 3.4, yaw: .4 }); await S.fade(0, 1);
    await S.lines([['lila', 'お弁当、三人分ある。', 'worry'], ['lila', 'ふたりなのに、って言ったら、「そのうち増えるよ」って。', 'smile'], ['lila', 'マルタさん、たまに未来を見てるの。主に、食べ物の。', 'joy'], ['lila', '行こう。街道を、東へ!', 'joy', 'point']]); T.give('hi_herb', 2); T.give('warp_scroll', 1);
  },
};
