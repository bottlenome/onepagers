# 髪も色も外した顔だけの下絵を、1枚に並べる: python flat.py 出力.png [表情] [顔 …]
# 3Dにする前に、ここで別の人に見えるかを確かめる(1人1秒ほど。numpy・scipy・Pillow が要る)
import sys,os,subprocess; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
if 'FACE' not in os.environ:
    from people import FACE; from PIL import Image; from concurrent.futures import ThreadPoolExecutor
    L=sys.argv[3:] or list(FACE); t=lambda f:sys.argv[1]+'.'+f+'.png'; c=min(5,len(L))
    with ThreadPoolExecutor(4) as T: list(T.map(lambda f:subprocess.run([sys.executable,__file__,sys.argv[2] if len(sys.argv)>2 else 'calm',t(f)],env=dict(os.environ,FACE=f),check=True),L))
    o=Image.new('RGB',(380*c,560*-(-len(L)//c)))
    for i,f in enumerate(L): o.paste(Image.open(t(f)),(380*(i%c),560*(i//c))); os.remove(t(f))
    o.save(sys.argv[1]); sys.exit()
import numpy as np, geo, expr
from PIL import Image,ImageDraw
nm=os.environ['FACE']; X=sys.argv[1]; T=expr.table()[expr.EX.index(X)]; I=expr.info(); S=3; W,Hh=380,560; cx,ey=190,265
im=Image.new('RGB',(W*S,Hh*S),(233,228,224)); d=ImageDraw.Draw(im); K=geo.K
ys=np.r_[np.linspace(-231,-205,14),np.linspace(-200,250,60)]; tt=np.linspace(-90,90,181); P=[geo.morph(geo.faceP(tt,y)) for y in ys]; 
def warpy(x,y):   # 絵の点 → 顔の上の点(正面)
    x=np.asarray(x,float); y=np.asarray(y,float); t=np.sign(x)*np.degrees(np.arcsin(np.clip(np.abs(x)/geo.W(y),0,1)**(1/.84))); q=np.stack([geo.faceP(np.array([a]),np.array([b]))[0] for a,b in zip(t,y)]); return geo.morph(q)[:,:2]
L=[(p[:,0].min(),p[p[:,0].argmin(),1]) for p in P]; R=[(p[:,0].max(),p[p[:,0].argmax(),1]) for p in P]; bot=P[0]
to=lambda Q:[((x+cx)*S,(ey-y)*S) for x,y in Q]
n=88*K['neck']; d.rectangle([(cx-n)*S,(ey+150)*S,(cx+n)*S,Hh*S],fill=(214,170,150)); 
for s in (-1,1): d.ellipse([(cx+s*158-26)*S,(ey-30)*S,(cx+s*158+26)*S,(ey+92)*S],fill=(240,205,185),outline=(60,35,40),width=5)
poly=to(L[::-1])+to([(a,b) for a,b in zip(bot[:,0],bot[:,1])])+to(R); d.polygon(poly,fill=(249,224,205)); d.line(poly,fill=(60,35,40),width=7)
def draw(row,part,rng,col,mirror=True,dy=0):
    xs=np.linspace(*rng,expr.N); lo,hi=T[row,:,part*2]+dy,T[row,:,part*2+1]+dy; on=hi>lo
    for s in ((-1,1) if mirror else (1,)):
        i=0
        while i<len(xs):
            if not on[i]: i+=1; continue
            j=i
            while j+1<len(xs) and on[j+1]: j+=1
            if j>i: a=warpy(s*xs[i:j+1],hi[i:j+1]); b=warpy(s*xs[i:j+1],lo[i:j+1]); d.polygon(to(np.vstack([a,b[::-1]])),fill=col)
            i=j+1
E_=(0,170); ink=(25,12,16); pen=(50,28,32); sk=np.array([249,224,205]); c=lambda *k:tuple(int(v) for v in sk*np.array(k))
draw(9,0,E_,c(.94,.906,.878)); draw(8,0,(-34,34),c(.88,.728,.673),False); draw(8,1,(-34,34),pen,False); draw(9,1,E_,c(.72,.54,.48)); draw(10,0,(-170,170),c(.74,.5,.45),False); draw(10,1,(-170,170),c(.8,.62,.56),False)
# 目: 白目の形で切りぬいて、ひとみを入れる
mask=Image.new('L',im.size,0); dm=ImageDraw.Draw(mask); xs=np.linspace(0,170,expr.N); on=T[0,:,1]>T[0,:,0]
ir=I['iris'][expr.EX.index(X)]; lay=Image.new('RGB',im.size,(246,246,249)); dl=ImageDraw.Draw(lay)
for s in (-1,1):
    if on.any(): dm.polygon(to(np.vstack([warpy(s*xs[on],T[0,on,1]),warpy(s*xs[on],T[0,on,0])[::-1]])),fill=255)
    x0,y0=warpy([s*ir[0]],[ir[1]])[0]; 
    for k,col in ((1,ink),(.87,(150,120,100)),(.5,(60,45,40))): dl.ellipse([(cx+x0-ir[2]*k)*S,(ey-y0-ir[3]*k)*S,(cx+x0+ir[2]*k)*S,(ey-y0+ir[3]*k)*S],fill=col)
    dl.ellipse([(cx+x0-ir[2]*.75)*S,(ey-y0-ir[3]*.6)*S,(cx+x0-ir[2]*.1)*S,(ey-y0-ir[3]*.0)*S],fill=(255,255,255))
im.paste(lay,(0,0),mask)
for r,p in ((0,1),(1,0),(1,1),(2,0),(2,1)): draw(r,p,E_,ink)
draw(3,0,E_,c(.707,.527,.478)); draw(3,1,E_,(70,48,44))
draw(5,0,(-75,75),pen,False,-150); draw(5,1,(-75,75),(77,30,36),False,-150); draw(6,1,(-75,75),(218,128,121),False,-150); draw(6,0,(-75,75),(246,246,248),False,-150); draw(7,0,(-75,75),pen,False,-150)
im.resize((W,Hh),Image.LANCZOS).save(sys.argv[2])
