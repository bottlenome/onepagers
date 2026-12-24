# 開発の手引き

設計は [design.md](design.md)、物語は [scenario.md](scenario.md)、町と迷宮の名前は [places.md](places.md)。

## 動かす

```sh
cd loveless-chronicle
npm install          # three.js と esbuild だけ
npm run dev          # http://localhost:8123/loveless-chronicle/ (直すたびに読み直すなら --watch も)
npm run build        # dist/ を作り直す。公開されるのは dist/ なので、src/ を直したら必ずコミットに含める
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
├── gfx/               描画。pipeline.js(影と合成) env.js(空気と光) terrain/grass/flora/water/sky/rain、arch.js(建物)、materials.js(人と魔物)、lod.js(遠目の形)
├── anim/              骨と動き。person.js(人型の組みたて) acts*.js(動作) gait.js(歩き) beast.js(獣)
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

どれも画面なし(Node だけ)で動く。ひとつ 10 秒〜2 分。

| 命令 | 何を確かめるか |
|---|---|
| `node test/names.mjs` | 表どうしの名前のつながり、素材の有無、遠目の形の付け忘れ |
| `node test/rules.mjs` | 成長・転職・強化・合成・売買・記録の決まり |
| `node test/words.mjs` | 結末より前に出してはいけない字 |
| `node test/hits.mjs` | 魔物とボスの全部の技が、本当に当たるか・よけられるか |
| `node test/species.mjs` | 魔物の体・部品・動きがそろい、組みたてて動かしても壊れないか |
| `node test/sites.mjs` | 町と迷宮の場所の名、立てるか、門から歩いて行けるか、大きさ |
| `node test/story.mjs [はじめ [おわり]]` | 物語を頭から終わりまで、本当に戦い・話しながら通す。`--shots` は、話し手の顔が画に入っているかも見る |
| `node test/side.mjs [places quests town duels jobs deep end]` | 寄り道: 依頼・宿・店・闘技場・影の試合・転職・隠し章・結末のあと |
| `node test/balance.mjs [boss arena field] --job=mage --diff=hard --n=4` | 手ごわさの測定(合否は出さない) |

画面の確認は、ブラウザ(Playwright)で `?debug` を付けて開き、`__LC.step(n, 1/30, 1)` で一こまずつ進めて撮る。
空や霧など描画の側の時計は、描いたとき(三つめの引数が真)にだけ進む。

## 素材を作り直す

素材はすべてプログラムから作る。Python 3 と numpy・scipy・numba・scikit-image・pillow・trimesh・fast-simplification。

| 作るもの | 命令(`tools/bake/` で) | 出力 |
|---|---|---|
| 地形 | `python terrain.py` | `assets/world/terrain.bin` |
| 町・屋外の建物 | `python towns.py [町…]` | `assets/world/sites/*.bin` `sites.json` |
| 迷宮・玉座の間 | `python interiors.py [名…]` | `assets/world/sites/<名>.{bin,json,nav}` |
| 人物と衣装 | `python people.py [名…]` | `assets/models/people/` |
| 魔物(獣・人型) | `python beasts.py [名…]` / `python folkmon.py [名…]` | `assets/models/beasts/` `people/` |
| 武器・小道具 | `python weapons.py` / `python props.py` | `assets/models/weapons.bin` `props.bin` |
| **遠目の形** | `python lods.py` | 上の人・魔物・武器の `.bin` に表を足す |

**人・魔物・武器を作り直したら、最後に必ず `lods.py` をかける。** 忘れると表が消えて、遠くの人まで細かい形で描く(`test/names.mjs` が知らせる)。

- 町の素材は建物の表 `arch_*.py` の組み合わせ。場所の名(`spots`)は [places.md](places.md) と一致させる。
- 曲と効果音: `python tools/audio/build.py`(fluidsynth・FluidR3_GM.sf2・ffmpeg が要る)。`python tools/audio/check.py` が音量と長さを測る。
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
