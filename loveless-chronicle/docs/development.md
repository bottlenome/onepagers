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

## 始まりの5分(`opening.html`)

新しい物語の1章のうち「荷車の仕事」と「関守」だけを試す頁。いまのゲーム(`index.html`)とは別で、記録も残さない。

- 同じ `dist/game.js` を読み、`<html data-opening>` の印で分かれる(`src/main.js`)。`npm run dev` なら http://localhost:8123/loveless-chronicle/opening.html
- `src/story/opening.js` が場面と戦い、`opening-kit.js` が荷車・関守・ふさがる傷・霧、`src/world/pass.js` が山道の形と「道の上の位置」。山道は、この頁を開いたときだけ地形をけずって作る(`assets/` の地形は変えない)
- 位置は `at(s, w)` で決める。s は道にそった距離(荷車が止まる所が 0、関守の持ち場が 62)、w は道の真ん中からの横のずれ
- 時間は、名前と職業を決めた時から測る(止めているあいだは数えない)。掴み = 坂の上から叫び声が聞こえた時、山場 = 関守の剣が止まった時。最後の画面に出る

## 検証

表のものは、どれも画面なし(Node だけ)で動く。ひとつ 10 秒〜2 分。画面のものは、表の下に。

| 命令 | 何を確かめるか |
|---|---|
| `node test/names.mjs` | 表どうしの名前のつながり、素材の有無、遠目の形の付け忘れ、向きのない面(黒い点になる)、輪郭線を描く点と描かない点のまざった面(黒いとげになる)、人の部品の有無、町の人の呼び名と姿(「〜の男」が女の人の体になっていないか) |
| `node test/rules.mjs` | 成長(武具と技ののび)・転職・無職と勇者・強化・合成・売買・記録の決まり |
| `node test/traits.mjs` | 特性と修行、弱化と見かわし、めったに出ない武具の落ちる割合 |
| `node test/guests.mjs` | 栞(ほかの人の主人公)の読み書き。こわれた栞・書きかえた栞を断るか、ぐちゃぐちゃな栞で落ちないか、見本の八人が育つか |
| `node test/words.mjs` | 結末より前に出してはいけない字 |
| `node test/hits.mjs` | 魔物とボスの全部の技が、本当に当たるか・よけられるか |
| `node test/species.mjs` | 魔物の体・部品・動きがそろい、組みたてて動かしても壊れないか |
| `node test/reach.mjs` | 武器・爪・牙が、当たりの瞬間に本当に相手の体へ届いているか(下の「近接わざの長さ」) |
| `node test/wild.mjs [--only=sheep,hen…\|cat\|scene]` | 野の生きものの居場所・過ごし方・逃げ方、町の猫をなでるまで、物語の場面で画の手前をふさがないこと |
| `node test/hunt.mjs [--only=story,board,load]` | 「たおせ」と言われた相手が、目印の所にかならず出るか。物語の三体、依頼板のどの依頼でも、形の読みこみが失敗しても、止まっても |
| `node test/script.mjs` | 台詞の抜き出しと書き戻しが、行き帰りで一字も変わらないか |
| `node test/scriptpage.mjs` | 台詞の直し頁を実際に押して、直しが保存され、台本(`docs/script/`)に戻るところまで。保存できない時・スマートフォンの幅、絵と台詞の組、台詞が変わった場面の「よし」が外れることも |
| `node test/sites.mjs` | 町と迷宮の場所の名、立てるか、門から歩いて行けるか、大きさ |
| `node test/story.mjs [はじめ [おわり]]` | 物語を頭から終わりまで、本当に戦い・話しながら通す。`--shots` は、話し手の顔が画に入っているかも見る |
| `node test/side.mjs [pick places quests town duels again guest jobs brave lair deep end]` | 寄り道: 花や宝箱にふれたあと歩けるか・依頼・宿・店・闘技場・影の試合・起こされてまた倒れたあとの挑みなおし・お城の闘技場・転職・無職で勝ちぬいて勇者になるまで・奥のボスがその場で湧きつづけるか(`lair --at=mine` で一か所だけ)・隠し章・結末のあと |
| `node test/opening.mjs [warrior mage priest thief] [--read=1.8] [--pick=1] [--skip]` | 始まりの5分(`opening.html`)を頭から題名まで通す。台詞が台本(`docs/script/1.md`)と同じか、どの職業でも関守に負けて先へ進むか、剣先が顔の前で止まるか、掴みが3分以内・山場が5分以内か。`--read` は文を読む遅さ |
| `node test/balance.mjs [boss arena field] --job=mage --diff=hard --n=4` | 手ごわさの測定(合否は出さない)。`--route='warrior:16 mage:16'` で転職の道順、`--ally=lila` で連れていく仲間を変える。道順の終わりに `~weaken~wind_feather` と書くと、特性と武具をつけられる |
| `node test/balance.mjs routes [--id=boss_gate,boss_dragon] [--n=4] [--part=1/4]` | **育て方の表**: 道順ごとに戦わせ、勝つはずの道が勝ち、負けるはずの道が負けるか。`src/data/tables.js` のボスの値・武具と技ののび・傷の式を変えたら必ず。`--id=arena` は無職の闘技場(`--m=4 --to=9` で第四試合から第九試合まで、`--src` で何に倒されたか、`--set=a15:atk:1.1` で第十五試合の相手の攻撃の倍率、`--run` で同じ身体のまま負けるまで続けて挑み、全勝の割合を出す)。`--set=boss_dragon:hp:9800` で、表を書きかえずに値を試せる |
| `node test/duel.mjs [--n=2] [--part=1/4]` | お城の闘技場の手ごわさ(合否は出さない)。見本の八人を総当たりさせる。`src/game/champ.js` の `CHAMP` や、`rules.js` の `DUEL` を変えたら |
| `node test/balance.mjs loop` | 転職した直後から、目当てのレベルまで戻る時間 |

### 本物の画面で通す(`test/play.mjs`)

上の検証は画面を使わないので、**画に残ったもの・重なり・おかしな字・画面の部品の漏れ**は見つけられない。それを探すのが、この自動の遊び手。
題名の頁から結末まで、本物のキー入力の道を通って進め、段が変わって静かになるたびに点検する。出発の前に `npm run build`。

```sh
npm i --no-save playwright && npx playwright install chromium     # はじめの一度だけ
node test/play.mjs --shots=/tmp/shots                             # 頭から結末まで(6分ほど)。段ごとに画を残す
node test/play.mjs c3_enter c3_dragon                             # 途中の段だけ
node test/play.mjs --touch --size=390x844                         # スマートフォン縦。横は --size=844x390
```

点検するのは、消え残り・部品の数・横ずれ・おかしな字と、せりふの枠が画面に収まっているか、会話の記録に見えない行がないか。町ごとに一人、立ち話もする。
画面の部品に付ける class の名は、ほかの部品と重ならないようにする(立ち話の印と地図の札が同じ `mini` だったせいで、せりふの枠が左へはみ出したことがある)。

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

## 台詞を直す

新しい物語の台本は `docs/script/*.md`(章ごとに一つ)。まだゲームには入っていない。書き方の決まりは [style.md](style.md)。読んで直すための頁(`tools/script/page/`、作者だけが見られる)に出し、直した分を台本へ書き戻す。

```sh
node tools/script/draft.mjs build <出す所>/script.json     # 台本を、頁が読む形にする。文体の決まりから外れた所も知らせる
node tools/script/draft.mjs apply 直し.json --dry           # 書き戻しの下見。--dry を外すと docs/script/ を書きかえる
node tools/script/shots/shoot.mjs <絵のフォルダ> n1.1 n3     # 場面の絵を撮る(場面の番号、または章。--part 1/4 で手分け)
node tools/script/shots/join.mjs <絵のフォルダ> <出す所>      # 撮った絵を場面ごとの束にする。台本とずれた絵、絵のない場面を知らせる
```

頁には、絵・動き・台詞をひと組にして並べる。絵は、いまのゲームの町・迷宮・人に台本どおりの位置と構えを取らせ、そのまま撮ったもの(800×450)。立ち位置・構え・顔つき・カメラは `tools/script/shots/scenes-1.js`〜`scenes-7.js` に、場面と「行の書き出し」で書く。**台詞や動きの書き出しを変えたら、その行の鍵も直して撮り直す**(鍵が台本にないと、撮る時に「台本にない」と出る)。家や城の中、塔の中はまだゲームに無いので、箱を組んだ仮の部屋(`rooms.js`)。顔や衣装が決まっていない人は、近い人の姿を仮に当てている(`people.js`)。絵は重いのでリポジトリには入れず、頁にだけ置く: `index.html`、`script.json`、`shots.json`、`shots/<場面>.json`(場面ごとの絵の束)。

`直し.json` は `[{ id, was, now?, cut?, add?: [{ name, text }] }]`。`was` がいまの文と違う行と、選ぶ言葉を消す・足す直しは、書かずに「手で」と知らせる。

1. 頁の保存先から `lines`(行ごとの直し)と `memos`(方針・話し方・場面への注文)を読む。`done` の付いた行は、もう入れたもの
2. 書きかえた行(`now` `cut` `add`)はそのまま入れる。任された行(`ask`、`memos` の `all`)は、注文と、その人がすでに直した行をお手本に、`docs/style.md` の決まりで言い直す
3. 変わった場面の絵を撮り直し、頁に新しい `script.json` `shots.json` と絵の束を入れ、入れた行に `done` を付ける。行の番号は文から作るので、直した行の番号は変わる

いまゲームで動いている前の物語の文は、`node tools/script/script.mjs extract <出す先.json>` で抜き出し、`apply` で `src/` へ書き戻せる。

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
| 闘技場の十五人(職・名前・強さの倍率・一言) | `src/data/tables.js` の `ARENA`。姿と戦い方は `src/data/arena.js`(並びは同じ)。技の長さが変わったら `reach.mjs --measure` で測り直す |
| だれが何を着るか・配色・年ごろ | `src/data/cast.js`(名のある人は `CAST`、呼び名だけの町の人は `TOWNSFOLK`。番号は `src/story/talk.js` の `F(…)` の二つ目) | 焼き直しは要らない |
| 顔の型(目・眉・鼻・あご) | `faces.py`(形の式は `face.py`) | `python people.py face_girl` |
| 髪型・ひげ | `hairs.py` | `python people.py hair_lila` |
| かぶりもの・背の飾り | `hats.py` | `python people.py gear_circlet` |
| 衣装 | `outfits.py`(仕立ての道具は `tailor.py`、体の形は `form.py`) | `python people.py wear_mage` |
| 人型の魔物の服とかぶりもの(盗賊・山賊頭・吸血鬼とその主・森の弓手・星図の魔術師・堕天使・妖精) | `foes.py`(翼や光の輪など、体から離れた物は `folkmon.py`) | `python people.py wear_vampire` |

- **アニメ風の塗りの頭**(始まりの5分の8人)は、上の表とは別の作り方をする。`python tools/hero/all.py` で `assets/models/people/` の `tface_*`(顔)と `thair_*`(髪)を作り直す(7秒ほど。numpy・scipy が要る)。顔のちがいは `tools/hero/people.py`(先に `tools/hero/flat.py` で、髪のない顔を並べて見る)、髪型は `hair_*.py`、目・まゆ・口と表情は `expr.py`。描くのは `src/gfx/toon.js`、動かすのは `src/anim/toon.js`。人の姿の表(`spec`)に `toon: { face, hair }` があると、この頭になる。手引きは `tools/hero/README.md`
- **顔の形を変えたら、顔の物差しで測る。** `cd tools/bake && python facecheck.py`。20 項目の範囲と、その決め方、目で見る項目は `docs/face-check.md` にある。
- **顔の下のふちは、体の首の中へ沈める。** 顔の型の `nin` は、体の首の太さを、頭の拡大(`person.js` の `HEAD_K`)で割ったものより少し細くする。太いと、首との境目に段が出る。
- **髪の細かさは、前と後ろで分ける。** `hairs.py` の `fk` が前の房の細かさ。上げすぎると、`fallen_angel`(長い髪)と `bandit_chief`(たてがみ+ひげ)が面の上限を超える。
- **顔の首と体の首の太さをそろえる。** 顔の型の `neck` は、その顔がのる体型の首と同じにする。太いと、えらの下が箱のように切れて、中が見える(`man` は体型 A 用、`big` は C 用に分けてある)。
- **胴に着る物の重みは、真下の体の点で決まる**(`form.py` の `wt`)。何枚重ねても同じ点に付いて動くので、内側が突き出ない。自前の重みを付けるときも、この決まりを守る。
- **見えない面は捨ててある**(`tailor.py` の `cull`)。腕を後ろへ回すと見えてしまう所が出たら、下に着る物の丈か、ここの幅を直す。
- **すそと脚**: すそは骨で揺れ、最後に画面の側で脚の外へ出す(`src/gfx/chara.js` の `legRide` と `legOut`)。脚の太さは、焼いた形から読み込みの時に測る。
- **すその関節**: 揺れる骨は前後左右に二つずつ。ひざより長い服(`outfits.py` の `LONG`)は、二つ目の関節をひざに置き、そこから先はすねの向きに合わせて垂らす。短い服は、ももの途中に置いて、すそをはずませる。長い服を足したら `LONG` に名前を書く(書かないと、座った時にすそが板のように前へ突きでる)。
- **重ね着のすその格子は、同じ高さに段を置く**(`tailor.py` の `LV` と `rows`)。段の高さがちがうと、膝で折れた所で、目のあらい布が近道をして、内側の布が外へ突きでる。二枚の波の数(`n`)もそろえる。
- **奥行きの段**: それでも数ミリは前後するので、上に重なる布の枚数を焼くときに数え(`sink`)、描くときに 1枚につき 1cm、見る向きに奥へ下げる。画面の上の位置は動かない。脚はさらに奥へ下げる。
- **肩掛け**(`poncho`)は、仕立てたときの上腕からの近さを保つように、描くときに腕の外へ押す。肩先では押す力を弱める(強いと、肩が箱のように角ばる)。えりぐりは首の近くから始め、肩の上が開かないようにする。
- **外套のへりと縁どり**は、いちばん近い布の点の重みをそのまま使う(`tailor.py` の `wcape`)。別の式で近似すると、風でゆれた時に布から離れて、すき間から向こうが見える。
- **固い物**(肩当て・草摺・小袋)は、一点の重みを全体に使う。肩当てだけは `wsh`。
- **高い襟と長い髪**: 襟(`collar`)に `tuck` を書くと、組み立てるときに(`src/gfx/models.js` の `tuckIn`)、うしろの髪を襟の内側へ入れる(`1`。`2` なら前の房も)か、襟の外へ流す(`-1`)。書かないと、髪が襟を突きぬける。
- **遠目の形**: 人の顔をもつ体は、近く 7万面・4〜5m より先 2.8万面・11m より先 1.4万面を上限にしている(`test/species.mjs`)。中と遠の上限は、はじめ 2.4万・1.23万だった。離れた髪の毛先が板のように欠けるので、髪を細かくした分だけ上げた。顔だけは、目を閉じる・笑う・口を開く形でも崩れないかを数えながら減らす(`lods.py` の `add_face`)。まつ毛や唇は 2〜3mm しかないので、体と同じ粗さで減らすと、離れたときに目鼻が消える。毛皮(`fur`)の毛束は、離れると間引かれる。
- **毛皮の遠目**: 毛束は `tailor.py` の `fur()` が作り、`lods.py` の `tufts()` が、点と面の数(十点・二十面)を目印に見つけて間引く。中では四つに一つ、遠くでは二つに一つを省き、残した房は長さを変えずに三段から二段へ減らす。**`fur()` の形を変えたら `tufts()` の数も合わせる**(合わないと一つも間引かれず、`test/species.mjs` が面の数で落ちる)。
- **輪郭線を描かない点**: 裏地と毛皮には線を引かない。線を引く点と引かない点が一枚の面にまざると、黒いとげになって飛びだす。減らす時も、しわの絵の切れ目をまたぐ時も、この二つを一つの点にまとめない(`lods.py` の `tag`)。
- **髪の下の頭**: 髪のある人は、頭のてっぺんの肌を 5mm へこませて描く(`src/anim/face.js`)。面の少ない遠目の髪のすき間から、肌がのぞかないようにするため。
- **顔の線は、離れるほど濃く**: 口と鼻の線は肌の絵に描きこんであり(幅 1〜2mm)、離れると画面の一点より細くなって、肌の色に負ける。`chara.js` の `ink` が、そのぶん濃くする。口だけ、ほかの線より強く補う。
- **顔の色づけ**: ほほの赤み・まぶたの影・鼻の下・くちびるは、絵ではなく `chara.js` の顔の塗りが描く。濃さは顔の型ごとに `person.js` の `PAINT` で決める。`blush: 0` の人(吸血鬼など)は、ほほの赤みが消え、くちびるも薄くなる。口の高さと幅は、焼いた顔のファイルが持っている(`eye.m`)
- **明るすぎる肌**: 灯りが重なっても、色みを保ったまま明るさだけを抑える(`endColor` の最初の行)。抑えないと、肌が白く飛んで顔が平らに見える
- **紙になった人**: 余白に入った人の顔には、ひとみの濃淡・まつ毛・眉・口を墨で残す。ひとみが消えると、にらんだ顔に見える
- **胸当ての光**: 丸い光が左右に並ぶと胸のふくらみに見えるので、片側に短い一すじだけを置く
- **立ちえりと髪**: 高い立ちえりの服は `person.js` の `COLLAR` に上端の高さを書く。えりの内側に入った髪は描かない
- **盾の置き方**は `src/anim/person.js` の `setShield`。平時と構えの二つの置き方を行き来する。新しい盾や大柄な服を足したら、腕の板金が盾を突きぬけないか、走る姿と斬る姿で見る。
- **武器を手にした人の身ぶり**: 右手は武器のために残す。右手だけの身ぶりは、左右を入れかえて左手でする(`src/anim/acts.js` の `lefty`)。両手だが主役が右手の身ぶりには `main:1`、武器を持つ右手を使う身ぶりには `rh:1`、武器の種類で別の動作に替えるものには `armed` を書く。立ち姿は `src/anim/person.js` の `REST_OF` と `CARRY`。杖と槍は、石突きが地面につくまで握りをずらす(`poleUpdate`)。
- **膝をつく・腰かける姿勢**には `low:1` を書く。`low` どうしは、いちど立ち上がらずに、そのまま移る。`low` から立つ時は 0.4 秒ほどかけてつなぐ(`person.js` の `act` と `stop`)。`low` のまま身ぶり(`up:1`)をさせると、腰と脚はそのままで、背から上と、その身ぶりが使う腕だけが動き、終わればもとの姿勢に戻る。
- **人さし指**: 四本の指はひとつの骨で曲がるが、人さし指だけは読み込みの時に三つの関節を足して分ける(`src/anim/hand.js`。焼いた形は変えない)。姿勢の `ix` を 1 にすると伸びる。
- **広い袖の中の腕**: 布から 3cm より内側の肌は間引くが、袖口からのぞける腕には `skin(…, bare=割合)` を書いて残す(`tailor.py` の `cull`)。書かないと、袖の奥で腕が欠ける。
- **手書きの文字**の柄は、布の柄 27(`chara.js` の `weave`)。言葉として読めないように、線だけを並べてある。

### 建物を直すときの約束

- **表の面しか描かない。** 建物の材質は片面だけなので、向きをまちがえた面や、板の裏は透けて消える。町の形は `arch_mend.py` が、人の立てる所からの光線で「外から裏が見える面」を探し、裏返すか、裏を足す(まわりの地面が原点より低い橋や崖の形には `@mesh(…, low=-3)` のように、その高さを書く)。迷宮は内側が見えるので、この自動の直しは効かない。面の向きに気をつける。
- **重なった面はずらす。** 同じ平面に同じ向きの面が重なると、ちらつく。`arch_flat.py` が書き出す直前に 4mm ずつ沈める。
- **保存の目盛りは共通。** 位置は格子に丸めて保存する。形ごとに格子の始まりが違うと、となりの区画との間に髪の毛ほどのすき間ができるので、始まりも目盛りの倍数にそろえてある(`write()`)。
- **店の人は、柱の陰に立たせない。** 売り場(`arch_shop.py` の `stall`)は、店の人の印をまんなかに置く。まんなかに柱が立つ店では `at=` で横へずらす。`python towns.py` を通さずに位置だけ直すときは、`sites.json` の `spots` も同じ値にする。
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
