# 開発の手引き

設計は [design.md](design.md)、物語は [scenario.md](scenario.md)、町と迷宮の名前は [places.md](places.md)。

## 動かす

```sh
cd loveless-chronicle
npm install          # three.js と esbuild だけ
npm run dev          # http://localhost:8123/loveless-chronicle/ (直すたびに読み直すなら --watch も)
npm run build        # dist/ を作り直す。公開されるのは dist/ なので、src/ を直したら必ずコミットに含める(警告が一つでもあれば失敗にする)
npm test             # 自動検証をぜんぶ(数分)
```

`file://` では動かない(素材を fetch で読むため)。GitHub Pages ではそのまま動く。

住所の後ろに付けられる印:

| 印 | はたらき |
|---|---|
| `?q=low` `medium` `high` | 画質を決め打ち |
| `?debug` | `window.__LC` に中身を出す(`{ g, ui, D, ST, R, audio, step(n, dt, draw) }`) |

## 作りの地図

```
src/
├── main.js            起動・画質えらび・解像度の自動調整
├── core/util.js       小さな計算
├── data/              表だけ(職業・武具・魔物・技・人物)
├── gfx/               描画。pipeline.js(影と合成) env.js(空気と光) terrain/grass/flora/water/sky/rain、arch.js(建物)、chara.js(人物)、materials.js(魔物・武器・小物)、lod.js(遠目の形)、warm.js(描く仕掛けを読みこみ中にそろえる。材質の種類を増やしたら、見本を足す)
├── anim/              骨と動き。person.js(人型の組みたて) face.js(顔と表情) acts*.js(動作) gait.js(歩き) beast.js(獣)
├── world/             地形・町・迷宮の読みこみと当たり判定
├── game/              あそび。game.js(進行) hero/ally/foe/boss、combat.js(技と弾) rules.js(数の決まり) state.js(記録) spawn.js(魔物の湧き) weather.js(雨と虹) input.js camera.js
├── story/             物語。steps.js(段の並び) director.js(進行役) stage.js(舞台の道具) ch*.js(台本) quests.js talk.js memory.js recap.js
├── audio/audio.js     曲・効果音・環境音
└── ui/                画面(DOM)
```

- **物語の段** `steps.js` に 37 段。いまの段は `st.step`。段には「どこへ(at)」「誰と(npc)」「何が起きる(scene)」「倒す相手(boss)」を書く。決戦は段に結びつく。
- **台本** `ch*.js` は `async 名(S, T)`。`S` は舞台(`S.lines` `S.close` `S.wide` `S.walk` `S.act` …)、`T` はあそびの側への頼みごと(`T.fight` `T.give` `T.piece` …)。
- 約束(Promise)は、あそびの時計が進むときだけ果たされる。検証で場面を回すときは `g.tick()` を呼びつづける。
- 「愛」「恋」の二字は、結末より前の画面には出さない(`test/words.mjs` が見張る)。主人公の言葉・説明・部品の名前も同じ。

## 検証

表のものは、どれも画面なし(Node だけ)で動く。ひとつ 10 秒〜2 分。画面のものは、表の下に。

| 命令 | 何を確かめるか |
|---|---|
| `node test/names.mjs` | 表どうしの名前のつながり、素材の有無、遠目の形の付け忘れ、向きのない面(黒い点になる)、輪郭線を描く点と描かない点のまざった面(黒いとげになる) |
| `node test/rules.mjs` | 成長・転職・強化・合成・売買・記録の決まり |
| `node test/words.mjs` | 結末より前に出してはいけない字 |
| `node test/hits.mjs` | 魔物とボスの全部の技が、本当に当たるか・よけられるか |
| `node test/species.mjs` | 魔物の体・部品・動きがそろい、組みたてて動かしても壊れないか |
| `node test/reach.mjs` | 武器・爪・牙が、当たりの瞬間に本当に相手の体へ届いているか(下の「近接わざの長さ」) |
| `node test/wild.mjs [--only=sheep,hen…\|cat\|scene]` | 野の生きものの居場所・過ごし方・逃げ方、町の猫をなでるまで、物語の場面で画の手前をふさがないこと |
| `node test/sites.mjs` | 町と迷宮の場所の名、立てるか、門から歩いて行けるか、大きさ |
| `node test/story.mjs [はじめ [おわり]]` | 物語を頭から終わりまで、本当に戦い・話しながら通す。`--shots` は、話し手の顔が画に入っているかも見る |
| `node test/side.mjs [pick places quests town duels jobs deep end]` | 寄り道: 花や宝箱にふれたあと歩けるか・依頼・宿・店・闘技場・影の試合・転職・隠し章・結末のあと |
| `node test/balance.mjs [boss arena field] --job=mage --diff=hard --n=4` | 手ごわさの測定(合否は出さない) |

### 本物の画面で通す(`test/play.mjs`)

上の検証は画面を使わないので、**画に残ったもの・重なり・おかしな字・画面の部品の漏れ**は見つけられない。それを探すのが、この自動の遊び手。
題名の頁から結末まで、本物のキー入力の道を通って進め、段が変わって静かになるたびに点検する。出発の前に `npm run build`。

```sh
npm i --no-save playwright && npx playwright install chromium     # はじめの一度だけ
node test/play.mjs --shots=/tmp/shots                             # 頭から結末まで(6分ほど)。段ごとに画を残す
node test/play.mjs c3_enter c3_dragon                             # 途中の段だけ
node test/play.mjs --touch --size=390x844                         # スマートフォン縦。横は --size=844x390
```

強さと持ち物は段に合わせて与えるので、手ごわさは測れない(それは `balance.mjs`)。画の良し悪しは、残した画を人が見て決める。

手で確かめるときは、ブラウザで `?debug` を付けて開き、`__LC.step(n, 1/30, 1)` で一こまずつ進めて撮る。
空や霧など描画の側の時計は、描いたとき(三つめの引数が真)にだけ進む。

### 近接わざの長さ(`src/data/reach.js`)

剣や牙の「本当に届く長さ」と「最も伸びる瞬間」は、骨を動かして測った表。**動き(`acts*.js`)・体・武器を変えたら測りなおす。** 手では直さない。

```sh
node test/reach.mjs --measure                       # 2〜3 分。分けて走らせるなら
node test/reach.mjs --measure --part=1/3 --json=a   # 1/3・2/3・3/3 を並べて走らせ、
node test/reach.mjs --merge=a,b,c                   # まとめる
```

## 素材を作り直す

素材はすべてプログラムから作る。Python 3 と numpy・scipy・numba・scikit-image・pillow・trimesh・fast-simplification。

| 作るもの | 命令(`tools/bake/` で) | 出力 |
|---|---|---|
| 地形 | `python terrain.py` | `assets/world/terrain.bin` |
| 町・屋外の建物 | `python towns.py [町…]` | `assets/world/sites/*.bin` `sites.json` |
| 迷宮・玉座の間 | `python interiors.py [名…]` | `assets/world/sites/<名>.{bin,json,nav}` |
| 人物(顔・髪・衣装・かぶりもの。人型の魔物の服も) | `python people.py [名の一部…]` | `assets/models/people/`(遠目の形と一覧 `people.json` も作る) |
| 魔物(獣 / 骸骨・翼・鎧など、人型の体と飾り) | `python beasts.py [名…]` / `python folkmon.py [名…]` | `assets/models/beasts/` `people/` |
| 武器・小道具 | `python weapons.py` / `python props.py` | `assets/models/weapons.bin` `props.bin` |
| **遠目の形** | `python lods.py [名の一部…]` | 上の人・魔物・武器の `.bin` に表を足す |

**人型の魔物と武器を作り直したら、最後に必ず `lods.py` をかける**(`people.py` と `beasts.py` は自分でかける)。忘れると表が消えて、遠くの人まで細かい形で描く(`test/names.mjs` が知らせる)。

### 人物を直すときの約束

部品は 4 種。頭にのせる物(顔・髪とひげ・かぶりもの)は全員で共用し、衣装は体型(A 中肉・B 女性・C 大柄)ごとに一つずつ焼く。1 着 10〜30 秒、47 着で 7 分ほど。

| 直したいもの | 開くファイル | 例 |
|---|---|---|
| だれが何を着るか・配色・年ごろ | `src/data/cast.js` | 焼き直しは要らない |
| 顔の型(目・眉・鼻・あご) | `faces.py`(形の式は `face.py`) | `python people.py face_girl` |
| 髪型・ひげ | `hairs.py` | `python people.py hair_lila` |
| かぶりもの・背の飾り | `hats.py` | `python people.py gear_circlet` |
| 衣装 | `outfits.py`(仕立ての道具は `tailor.py`、体の形は `form.py`) | `python people.py wear_mage` |
| 人型の魔物の服とかぶりもの(盗賊・山賊頭・吸血鬼とその主・森の弓手・星図の魔術師・堕天使・妖精) | `foes.py`(翼や光の輪など、体から離れた物は `folkmon.py`) | `python people.py wear_vampire` |

- **顔の首と体の首の太さをそろえる。** 顔の型の `neck` は、その顔がのる体型の首と同じにする。太いと、えらの下が箱のように切れて、中が見える(`man` は体型 A 用、`big` は C 用に分けてある)。
- **胴に着る物の重みは、真下の体の点で決まる**(`form.py` の `wt`)。何枚重ねても同じ点に付いて動くので、内側が突き出ない。自前の重みを付けるときも、この決まりを守る。
- **見えない面は捨ててある**(`tailor.py` の `cull`)。腕を後ろへ回すと見えてしまう所が出たら、下に着る物の丈か、ここの幅を直す。
- **すそと脚**: すそは骨で揺れ、最後に画面の側で脚の外へ出す(`src/gfx/chara.js` の `legRide` と `legOut`)。脚の太さは、焼いた形から読み込みの時に測る。
- **すその関節**: 揺れる骨は前後左右に二つずつ。ひざより長い服(`outfits.py` の `LONG`)は、二つ目の関節をひざに置き、そこから先はすねの向きに合わせて垂らす。短い服は、ももの途中に置いて、すそをはずませる。長い服を足したら `LONG` に名前を書く(書かないと、座った時にすそが板のように前へ突きでる)。
- **重ね着のすその格子は、同じ高さに段を置く**(`tailor.py` の `LV` と `rows`)。段の高さがちがうと、膝で折れた所で、目のあらい布が近道をして、内側の布が外へ突きでる。二枚の波の数(`n`)もそろえる。
- **奥行きの段**: それでも数ミリは前後するので、上に重なる布の枚数を焼くときに数え(`sink`)、描くときに 1枚につき 1cm、見る向きに奥へ下げる。画面の上の位置は動かない。脚はさらに奥へ下げる。
- **肩掛け**(`poncho`)は、仕立てたときの上腕からの近さを保つように、描くときに腕の外へ押す。
- **外套のへりと縁どり**は、いちばん近い布の点の重みをそのまま使う(`tailor.py` の `wcape`)。別の式で近似すると、風でゆれた時に布から離れて、すき間から向こうが見える。
- **固い物**(肩当て・草摺・小袋)は、一点の重みを全体に使う。肩当てだけは `wsh`。
- **高い襟と長い髪**: 襟(`collar`)に `tuck` を書くと、組み立てるときに(`src/gfx/models.js` の `tuckIn`)、うしろの髪を襟の内側へ入れる(`1`。`2` なら前の房も)か、襟の外へ流す(`-1`)。書かないと、髪が襟を突きぬける。
- **遠目の形**: 人の顔をもつ体は、近く 7万面・4〜5m より先 2.8万面・11m より先 1.4万面を上限にしている(`test/species.mjs`)。中と遠の上限は、はじめ 2.4万・1.23万だった。離れた髪の毛先が板のように欠けるので、髪を細かくした分だけ上げた。顔だけは、目を閉じる・笑う・口を開く形でも崩れないかを数えながら減らす(`lods.py` の `add_face`)。まつ毛や唇は 2〜3mm しかないので、体と同じ粗さで減らすと、離れたときに目鼻が消える。毛皮(`fur`)の毛束は、離れると間引かれる。
- **輪郭線を描かない点**: 裏地と毛皮には線を引かない。線を引く点と引かない点が一枚の面にまざると、黒いとげになって飛びだす。減らす時も、しわの絵の切れ目をまたぐ時も、この二つを一つの点にまとめない(`lods.py` の `tag`)。
- **髪の下の頭**: 髪のある人は、頭のてっぺんの肌を 5mm へこませて描く(`src/anim/face.js`)。面の少ない遠目の髪のすき間から、肌がのぞかないようにするため。
- **盾の置き方**は `src/anim/person.js` の `setShield`。平時と構えの二つの置き方を行き来する。新しい盾や大柄な服を足したら、腕の板金が盾を突きぬけないか、走る姿と斬る姿で見る。
- **手書きの文字**の柄は、布の柄 27(`chara.js` の `weave`)。言葉として読めないように、線だけを並べてある。

### 建物を直すときの約束

- **表の面しか描かない。** 建物の材質は片面だけなので、向きをまちがえた面や、板の裏は透けて消える。町の形は `arch_mend.py` が、人の立てる所からの光線で「外から裏が見える面」を探し、裏返すか、裏を足す(まわりの地面が原点より低い橋や崖の形には `@mesh(…, low=-3)` のように、その高さを書く)。迷宮は内側が見えるので、この自動の直しは効かない。面の向きに気をつける。
- **重なった面はずらす。** 同じ平面に同じ向きの面が重なると、ちらつく。`arch_flat.py` が書き出す直前に 4mm ずつ沈める。
- **保存の目盛りは共通。** 位置は格子に丸めて保存する。形ごとに格子の始まりが違うと、となりの区画との間に髪の毛ほどのすき間ができるので、始まりも目盛りの倍数にそろえてある(`write()`)。
- **明るさは頂点に焼く。** 大きな壁を1枚の面で作ると、まんなかの影や光が出ない。`panel(step=…)` で割る。
- 焼いた形は `tools/bake/__pycache__/arch/` に取っておき、次は変わった形だけを焼く。ふだんは部品の道具箱(`arch.py` など)を直すと全部焼きなおしになる(4コアで 15 分ほど)。`ARCH_KEEP=1` を付けると、その形の関数を直したものだけを焼く(道具箱の直しは反映されないので、仕上げには使わない)。

### そのほか

- 町の素材は建物の表 `arch_*.py` の組み合わせ。場所の名(`spots`)は [places.md](places.md) と一致させる。
- 曲と効果音: `python tools/audio/build.py`(fluidsynth・FluidR3_GM.sf2・ffmpeg が要る)。効果音だけなら `build.py sfx [名…]`(numpy だけで足りる)。`python tools/audio/check.py` が音量と長さを測る。
- 書体: 画面に出る字だけを集めている。**新しい漢字を台本に足したら**、`npm i --no-save @fontsource/shippori-mincho @fontsource/zen-kaku-gothic-new` のあと `python tools/fonts.py node_modules/@fontsource`。足りない字は端末の書体で出る。

## 記録(セーブ)

localStorage の `loveless-chronicle-0`〜`2`(3枠。遊んでいる枠に自動で書く)と `loveless-chronicle-settings`。形が変わったら `state.js` の `migrate` に書き足す。
原作の記録 `onepagers-browser-rpg` は**読むだけ**で、書き換えない(隠し章の焚き火に、原作の主人公の名が出る)。

## 使わせてもらっているもの

| もの | 使いみち | 許諾 |
|---|---|---|
| [three.js](https://threejs.org/) 0.170 | 描画の土台 | MIT |
| FluidR3 GM SoundFont(Frank Wen) | 曲と効果音の一部の音色(焼き込んだ音だけを置く) | MIT |
| しっぽり明朝 / Zen角ゴシック New | 画面の書体(使う字だけに縮めた) | SIL OFL 1.1(`assets/fonts/LICENSE.txt`) |

人物・魔物・建物・曲・物語は、この作品のために作ったもの。

## わかっている弱いところ

- **実機のGPUで動かしていない。** 画質の三段と自動調整は、描く量から決めた見積もり。
- **音を人が聴いていない。** 音量・長さ・割れ・ループのつなぎ目は測ったが、良し悪しは確かめていない。
- **手ごわさは自動の戦いで決めた。** 人が遊ぶと、易しすぎる・難しすぎるところが出るはず。`src/game/combat.js` の `DIFF` と `src/data/bosses.js` で直す。
- 台本の声は無い(文字と、短い声色の音だけ)。
- **人物の細かい所**: 低画質で布の重なる所に、短い点線が残ることがある。バルトロが大きく踏みこんで斬ると、前垂れが盾の角から 3cm ほど出る。遠くの束ね髪は、近づいて見ると平たい面が見える。
