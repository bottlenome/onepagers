# LOVELESS CHRONICLE 主人公の全身3D試作

[設定画のPR #57](https://github.com/bottlenome/onepagers/pull/57) をもとにした3案。ゲーム内の衣装 `assets/models/people/wear_warrior_A.bin` を読み、腕を下げた立ち姿で固定した。顔と髪は新規に造形している。ゲーム本編や `tools/hero/` の頭部試作とは独立している。

| [A　藍色の跳ね髪](../../docs/chara/hero-m/3d/Hero-A.glb) | [B　赤銅の巻き髪](../../docs/chara/hero-m/3d/Hero-B.glb) | [C　銀の分け髪](../../docs/chara/hero-m/3d/Hero-C.glb) |
|---|---|---|
| ![A](../../docs/chara/hero-m/3d/A.webp) | ![B](../../docs/chara/hero-m/3d/B.webp) | ![C](../../docs/chara/hero-m/3d/C.webp) |

## 確認方法

`loveless-chronicle/` から次を実行して [3Dビューア](http://localhost:3000/) を開く。静的ホストに置く場合は `docs/chara/hero-m/3d/` 内のファイルをまとめて置く。ブラウザがモデルを取得するために HTTP または HTTPS が必要。

```sh
python3 -m http.server 3000 --directory docs/chara/hero-m/3d
```

- 起動時はCの胸像。ドラッグで回し、ピンチまたはホイールで拡大・縮小する。「正面」で向きと倍率を戻す。
- 顔・胸像・全身の構図、5表情、A・B・Cを切り替えられる。「GLB ↓」から選択中の全身モデルを保存できる。
- WebGL 2 を使えない場合も3案の画像を切り替えられる。「画像一覧」からは JavaScript を使わずに3案とCの側面・背面・全身が見られる。

## データと再生成

GLBには頂点カラーと表情のシェイプキーを格納。Blenderでは Expression オブジェクトで Smile・Anger・Surprise・Pain のうち1つを1、残りを0にする。すべて0で通常顔。体のボーンや歩行アニメーションは含まない。輪郭線とセル調の陰影はビューア側で描画する。

`loveless-chronicle/` から Python 3、NumPy、SciPy で3案の GLB を再生成できる。検証には Blender 4.3 を使用。WebP はビューアの描画を保存した比較用画像で、再生成時には更新されない。

```sh
python3 tools/hero-abc/build.py
blender -b --factory-startup --python-exit-code 1 --python tools/hero-abc/validate.py
```
