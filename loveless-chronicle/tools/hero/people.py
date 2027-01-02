# 人ごとの顔のちがい。どれも主人公(hero)の顔を動かして作る。長さの単位は geo.py と同じ
# 立体: jaw あごの張り, chin あご先の幅, cheek ほお, len 目からあご先までの長さの割合, nose 鼻の出, neck 首の太さ, wide 顔の幅
# 絵: ew eh 目の幅と高さ, et 目じりの上がり, lash まつ毛の太さ, wing まつ毛のはね, ir ひとみの大きさ, by 眉の高さ, bt 眉の太さ, ba 眉じりの上がり, mw 口の幅, crease しわ
FACE=dict(
    hero=dict(neck=.95),
    kanna=dict(jaw=-.05,chin=.06,cheek=.02,len=.925,nose=.80,neck=.77,wide=.985,ew=1.06,eh=1.24,et=3,lash=1.15,wing=1,ir=1.13,by=5,bt=.74,ba=2,mw=.84),
    woman=dict(jaw=-.05,chin=.02,cheek=-.01,len=.955,nose=.86,neck=.77,wide=.975,ew=1.05,eh=1.02,et=4,lash=1.2,wing=1,ir=1.03,by=5,bt=.70,ba=0,mw=.88),
    man=dict(jaw=.05,chin=.16,cheek=-.02,len=1.02,nose=1.10,neck=1.0,ew=.98,eh=.86,et=1,ir=.95,by=-1,bt=1.35,ba=-2,mw=1.06),
    big=dict(jaw=.13,chin=.42,cheek=.0,len=1.04,nose=1.22,neck=1.30,wide=1.03,ew=.92,eh=.76,et=-2,lash=.85,ir=.88,by=-1,bt=1.75,ba=-4,mw=1.18,crease=1),
)
