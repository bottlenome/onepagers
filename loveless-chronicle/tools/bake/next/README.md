# 髪・顔・ひげの作り直し(試作)

ゲームにはまだ入れていません。見た目が決まったら `hairs.py`・`faces.py`・`hats.py`・`src/` へ移して、この置き場は消します。

- `sheet2.py` — 髪の面。道すじの間を一枚の面にして、大きな束と毛先の二段で切り分ける
- `hair4.py` — 髪6種(swept long elf mane wolf pony)。`hair3.py` は、ここから使う小道具だけが残っている
- `proto.py` — 顔6種(jten jmaru jlady jnaga jkaku jfuto)。`jaw_fit_*.json` はあごの幅
- `beard2.py` — ひげ4種(full lng goat must)。ひとかたまりの面で作る
- `gearfit.py` — 忍者の覆面を、新しい鼻に当たらない分だけ前へ出す
- `people6.json` — 見比べに使っている6人の設定(顔の型、髪、ふだんの顔つき)
- `chara.patch` — `src/` への変更(髪の光と影、顔の影、肌、まゆ、目、かぶりものの下の髪、ふだんの顔つき)

書き出し先と読みこみ元の道は、作業用の置き場のままです。
