# 髪・顔・ひげの作り直し(試作)

ゲームにはまだ入れていません。見た目が決まったら `hairs.py`・`faces.py`・`src/gfx/chara.js` へ移して、この置き場は消します。

- `hair3.py` — 髪5種(swept long pony wolf mane)。根元はひと続きの面で、先だけが大小の房に割れる
- `proto.py` — 顔6種(jten jmaru jlady jnaga jkaku jfuto)。`jaw_fit_*.json` はあごの幅
- `beard2.py` — ひげ4種(full lng goat must)。ひとかたまりの面で作る
- `chara.patch` — `src/gfx/chara.js` への変更(髪の光と影、顔の影、肌、まゆ、目)

書き出し先と読みこみ元の道は、作業用の置き場のままです。
