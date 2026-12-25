# 町・建物・ダンジョンの仕様

地形(`assets/world/terrain.bin`)の上に置く建物と、内部(ダンジョン・玉座の間)の決めごと。
造形は `tools/bake/arch*.py`、読み込みは `src/world/site.js`、材質は `src/gfx/arch.js`。

## 1. 共通の決まり

- 単位 m。x=東、z=南が正、y=上。地形の高さに合わせて置く(`tools/bake/terrain.py` が作った高さを読む)。
- 主人公は身長 1.75m、半径 .32m。戸口は幅 1.3m 以上・高さ 2.3m 以上。主な通りは幅 6m 以上、軒は 2.7m 以上(カメラが引っかからないように)。
- 店・宿・ギルド・工房は**建物の中に入らず、通りに面した開けっ放しの売り台や縁先で用が足りる**形にする(最短導線)。
- 絵の方向は「紙とインクと光」。手描き絵本の町。直線を少しゆがませ、屋根はわずかにたわみ、壁は下が広い。角は面取り。量産の箱に見えないこと。
- 夜は窓と灯籠が灯る。余白(`uBlank`)に触れた所は自動で紙になる。
- 既存作品の建物・紋章・意匠に似せない。文字は読める字を書かない(絵文字的な看板: 寝台・剣・盾・瓶・本・歯車など)。

### 出力

```
assets/world/sites/
├── sites.json      屋外すべての配置(起動時に読む)
├── far.bin         遠景用の粗い形(起動時に読む。400KB 以下)
├── <site>.bin      近景の形(近づいたら読む。1つ 1.5MB 以下)
├── <内部>.bin / <内部>.json / <内部>.nav     ダンジョンなど(入る時に読む。.bin は 2.5MB 以下)
```

`.bin` は design.md の形式そのまま(骨なし)。配色枠(mat.a)は屋外・内部とも次の意味で使う。

| 枠 | 意味 |
|---|---|
| 0 | ふつう |
| 1〜4 | 配置ごとに差し替える色(1=壁 2=屋根 3=木部 4=布) |
| 9 | 夜だけ光る(窓・灯籠) |
| 10 | いつも光って揺らぐ(炎・炉) |
| 11 | 風ではためく布(mat.g の発光欄を「ひらめきの強さ」として使う) |
| 12 | いつも光る(水晶・紋・裂け目) |

`sites.json`

```
{ "mesh": { "cottage_a": { "walls":[[cx,cz,hx,hz,角度,y0,y1],…], "posts":[[x,z,r,y0,y1],…], "floors":[[cx,cz,hx,hz,角度,y,y2?],…], "lights":[[x,y,z,"#色",強さ,届く距離,揺らぎ0/1,夜だけ0/1],…] }, … },
  "sites": { "town1": { "c":[x,z], "r":半径,
      "place":[ {"m":"cottage_a","p":[x,y,z],"r":角度,"s":倍率,"pal":{"1":"#…","2":"#…"}}, … ],
      "spots":{ "inn":[x,y,z,角度], … }, "flora":[[種類,x,z,倍率,種,色番号],…], "walk":[[[x,z],…],…],
      "move":[ {"m":"windmill_sail","p":[x,y,z],"r":角度,"axis":[0,0,1],"speed":.4}, … ] }, … } }
```

- 角度は y 軸まわりのラジアン。0 で +z を向き、+ で +x へ回る(three.js の `rotation.y` と同じ)。人の向きも同じ。
- `floors` は歩ける台(階段・桟橋・橋・高床)。`y2` があれば手前(-z)から奥(+z)へ y→y2 に傾く坂。段差 .45m までは歩いて上がれる。
- `spots` は人や出来事の立ち位置。`_c` は客(主人公)の立つ所。
- 店の人の足もとが客より低い店では、`arch_site.py` の `settle()` が見えない台(`stand`)を店の人の下に敷く。`sites.json` を手で直して店の人を動かすときは、**`stand` の置き場所も同じだけ動かす**(残すと床から浮く。`test/sites.mjs` が知らせる)。
- `stone` は道しるべの石**そのものではなく**、石の手前 1.55m の立つ所で、向きは石のほう。石は建物の側(`standing`)に一つだけ置いてあり、話しかけの的は `director.js` の `populate` が 1.4m 先に置く。着いた人は `arrive(町)` で、さらに .9m 下がって石に背を向ける。

### 内部の `.nav`(gzip)

先頭 4 バイト = ヘッダ長、JSON `{x0,z0,cell,w,h}`、続けて
`dist` Uint8(w×h、最寄りの壁までの距離 ÷0.05m、255=12.75m 以上、0=壁の中)、
`floor` Int16(床の高さ cm)、`ceil` Int16(天井の高さ cm、空が見える所は 32767)。
内部の座標は各自の原点。床が上下に重なる作りは避ける(1つの xz に床は1つ)。

### 読み込み側(`src/world/site.js`)

```js
const sites = await Sites.load(base);      // sites.json + far.bin
sites.group; sites.update(camPos, dt);     // 近づいたら読み、遠近の切替、動く物、旗
sites.ready(id)                            // その町の近景がそろう Promise
sites.spot('town1','inn')                  // {x,y,z,yaw}
sites.collide(p, r)                        // p{x,y,z} を壁の外へ押し出す(true=触れた)
sites.floor(x, z, y)                       // y+.5 以下でいちばん高い床。無ければ -Infinity
sites.ray(a, b, r=.15)                     // a→b で最初に壁に当たる割合 0..1(カメラ用)
sites.lights(pos, n, night)                // 近い順に [{x,y,z,r,g,b,range}]
sites.flora                                // Flora.add に渡す並び
const inn = await Interior.load('mine', base);  // 同じ関数 + ceil(x,z), rooms, chests, ores, flowers, air
```

## 2. 屋外の場所

### town1 始まりの町 (-470, 330) 半径58 高さ14
辺境の小さな村。木組みと漆喰、茅と素焼き瓦。東門に R1、北西に R10(リラの丘へ)、北東の畑 `farm` (-396,268)。
中央の広場に井戸と大きな木。家は8〜10軒、風車1、垣根・荷車・樽・洗濯物・花壇。
`stone` `square` `well` `gate_e` `gate_nw` / `inn` `inn_c` `inn_door` `seat1`〜`seat6`(宿の広縁の席。腰の高さ.42) / `guild` `guild_c` `board`(依頼板) / `job` `job_c` `job_ring`(転職場: 柱に囲まれた屋根のない円い石舞台。中央に輪、奥に大きな本の台) / `shop_town1_general` `_c` / `toma`(庭先の席) `toma_c` `toma_table` / `mayor` `mayor_c` / `pino` `nono`(遊び場) / `marta_night`(夜、宿の裏の腰かけ) / `npc1`〜`npc8`

### lilac リラの丘 (-545, 262)
頂に大きなリラの木(木は flora `['lilac',-545,262,1,.3,0]`)。木の前に割れる前の**石像の台座**、低い石垣、古い腰かけ、海と塔を望む崖。
`statue` `statue_c` `bench` `view` `path`

### farm 東の畑 (-396, 268)
畝、麦、納屋、かかし、柵。`farmer` `blank_c`(余白が広がる中心) `barn` `npc1` `npc2`

### camp 隊商の休み場 (-118, 388)
街道脇。幌馬車3台(1台は横倒し)、荷、焚き火、丸太の席。`wagon1` `wagon2` `fire` `seat1`〜`seat5` `ambush1`〜`ambush6`(盗賊の現れる位置) `boss`

### porttown 港町 (70, 500) 半径78 高さ3.6(z>520 で海へ下る。海面 y=0)
白い漆喰と石、青と赤茶の屋根が段々に並ぶ。北門(80,450)から岸壁へ下る大通り、市場、桟橋3本、小舟、造船台に**未完成の船**、東の突堤に**灯台**(高さ26m以上)、西寄りに**闘技場**(内径15m以上の砂の円形舞台、入口2つ、中に入れる)。
`stone` `gate_n` `gate_w` `gate_e` `market` / `inn` `inn_c` `seat1`〜`seat6` / `shop_port_weapon` `shop_port_armor` `shop_port_item`(各 `_c`) / `job` `job_c` `job_ring`(上級転職場: 丸屋根と色硝子の円堂。開けた柱廊) / `board` / `arena` `arena_c` `arena_in` `arena_mid` `arena_foe` / `quay1`〜`quay8`(岸壁で海を向く立ち位置、灯流し) `pier_end` / `edda` `lighthouse` / `shipwright` `ship` / `beach` / `npc1`〜`npc10`

### castle 城 (20, -40) 半径104 高さ34(北の (20,-98) に +7m の高台)
城壁と三つの門: 南(20,62)、西(-85,-50)、東(125,-50)。南門から大通り、噴水の広場、両側に石造りの家並み、奥の高台に**王城**(高さ60m以上、尖塔。どこからでも見える)。
`stone` `gate_s` `gate_w` `gate_e` `plaza` / `inn` `inn_c` / `bank` `bank_c` / `warehouse` `warehouse_c` / `shop_castle_item` `_c` / `tavern` `tavern_c` `seat1`〜`seat8`(酒場の外席) / `library` `library_c`(学者の塔の足もと) / `shadow` `shadow_c`(影闘技の受付) `shadow_mid`(黒い鏡のような円い舞台、半径12m) / `keep_door` `keep_door_c` / `guard1`〜`guard6` / `npc1`〜`npc10`

### minetown 鉱山の町 (520, 300) 半径52 高さ72
灰色の石と太い材木、急な石板屋根、煙突。奥に**鍛冶場**(炉・金床・大きなふいご)。軌道が坑口へ続く。
`stone` `gate_w` `gate_mine` / `inn` `inn_c` / `shop_mine_general` `_c` / `smith` `smith_c` `anvil` / `mina` `elza` `mina_door`(小さな家) `perch`(のちに竜の子がとまる岩) / `miner_boss` `seat1`〜`seat6`(仕事のない鉱夫の腰かけ) / `npc1`〜`npc6`

### minegate 坑口 (592, 345)
崖に組まれた材木の坑口、灯籠、鉱石の山、トロッコ。`door` `door_c` `npc1`

### elfvillage エルフの里 (-400, -390) 半径62 高さ48
中央奥に**大樹**(高さ70m以上、幹の半径6〜8m、枝を広げた樹冠)。根と枝に抱かれた木の実のような丸い家、吊り橋(飾り)、吊り灯籠、泉、苔むした石。南東(-350,-345)に R5、南西(-440,-440)に R6。
`stone` `gate_se` `gate_sw` / `inn` `inn_c` / `shop_elf_weapon` `shop_elf_armor` `shop_elf_item`(各 `_c`) / `synth` `synth_c`(蒸留器と釜) / `enhance` `enhance_c`(光る水盤の祭壇) / `sequoia` `sequoia_c`(大樹の根もとの席) / `tree` / `spring` / `names`(名を彫った木札が風に鳴る柱) / `npc1`〜`npc8`

### demon 魔の森の奥 (-615, -640) 半径40 高さ46
ねじれた根の玉座、輪になった名札の石板、奥に一本だけ白い花の木(妃の木。flora `['oak',…]` ではなく造形で。幹は低く、白い小花)。中央は半径22mの開けた戦いの場。
`entry` `arena_mid` `throne` `myrtle` `myrtle_c` `laurel_tree`(王が木に還る場所。妃の木の隣) `tab1`〜`tab5`

### lasttown 最後の街 (430, -440) 半径60 高さ58
かつて美しかった石の街。回廊、鐘楼、待つ人の腰かけが街道を向いて並ぶ。家の半分は窓も戸も描かれていない「書きかけ」の姿(のっぺりした白い壁)。蝋燭。
`stone` `gate_s` `gate_ne` / `inn` `inn_c`(ハンナ) / `shop_last_weapon` `shop_last_armor` `shop_last_item`(各 `_c`) / `bell` / `wait1`〜`wait8`(腰かけ。街道を向く) / `balcony`(街と塔の見える高台) `balcony_c` / `npc1`〜`npc8`

### castlegate 古城 (545, -170) 半径46 高さ68
崩れた大きな古城の外観。跳ね橋、折れた塔、枯れ蔦、門。`door` `door_c` `view` `heather`

### towergate 終頁の塔 (610, -610) 半径62 高さ76
高さ 260m 以上の白い塔。**積み重なった頁**が螺旋にずれながら空へ昇る形。上は破れて紙片が浮かぶ。どこからでも見える最大の目印。足もとに大階段と門。`door` `door_c` `view`

### 橋(bridges)
街道 R1・R3・R5 が川を渡る所に石橋・木橋。道の高さと川の水面(`worlddata.py` の RIVER_H)に合わせる。

## 3. 内部

どれも1つの続いた空間。`<id>.json` は `place`(.bin の形をそのまま並べるなら省略可)、`lights`、`spots`、`walls` は不要(nav が受け持つ)、加えて

```
"rooms":[{"id":"hall","x":…,"z":…,"r":…,"lv":21,"foe":true}, …]      敵の出る部屋と階層
"chests":[[x,y,z,角度],…], "ores":[[x,y,z],…], "flowers":[[x,y,z],…], "air":{"fog":"#…","amb":…}
```

| id | 名 | 階層 | 作り |
|---|---|---|---|
| mine | 鉱山 | 21〜30 | 自然の洞窟に坑道の材木と軌道。入口の広間 → 曲がった坑道 → 地底湖と光る水晶の大空洞(橋) → 採掘場 → 昇降機の広間 → **竜の巣**(半径26m以上、天井の穴から光、骨と宝、中央奥に卵を抱く窪み `nest`)。`entry` `lift1` `lift2` `boss` `boss_c` `nest` `egg` `exit` |
| oldcastle | 古城 | 21〜25 | 玄関の広間 → 西に**図書室**(顔の描かれた肖像 `portrait`、`library_c`) → 東に食堂 → 枯れた中庭(空が見える) → 舞踏の間 → **円卓の間**(半径20m以上。壊れた円卓と六つの椅子 `chair1`〜`chair6`)。`entry` `boss` `boss_c` `hidden`(深層への隠し階段) `exit` |
| deep | 古城・深層 | 25〜35 | 地下へ続く回廊と納骨堂。四つの小部屋(剣/本と杖/短剣/大剣の気配)の先に、**五人の焚き火の跡**の大広間(半径20m以上)。`entry` `fire` `sit1`〜`sit5` `hero1`〜`hero4` `exit` |
| tower | 終頁の塔 | 25〜35 | 年代記の内側。紙の床と墨の壁。円い広間5つを頁の階段・渡り廊下でつなぐ。各広間の奥に場面の書き割り(墨の立体): ①苗木と小さな丘 ②転職場 ③小さな家と戸口 ④人のいない通り ⑤丘の墓。最後に大階段と**頂上**(半径28m以上、空と裂け目が見える)。`entry` `mem1`〜`mem5` `mem1_c`〜`mem5_c` `boss` `boss_c` `exit` |
| throne | 玉座の間 | — | 色硝子の光が落ちる長い広間。柱、赤い敷物、玉座、顔の白い王妃の肖像。`entry` `king` `jorg` `guard1` `guard2` `portrait` `c1`〜`c4`(一行の立ち位置) |

- 戦いの場は柱や段差を減らし、床をなだらかに。通路の幅は 5m 以上。天井は 5m 以上(戦いの場は 9m 以上)。
- 内部の `.nav` の外側(壁の向こう)は見えないので作らなくてよい。
