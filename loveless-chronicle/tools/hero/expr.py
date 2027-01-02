# 表情: 目・まゆ・口の形を「x ごとの上の端と下の端」の表にする。src/anim/toon.js がこの表を混ぜて、その場で描く。
# 形を混ぜても二重写しにならず、近づいても線がぼやけない。単位は geo.py と同じ
import numpy as np
from scipy.interpolate import CubicSpline
from geo import crv, K
N=192; EX=['calm','smile','angry','surprise','pain','closed','glad','sad','talk','shout']
def sp(pts,n=60,closed=False):
    p=np.array(pts,float)
    if closed: p=np.vstack([p,p[:1]])
    t=np.r_[0,np.cumsum(np.sqrt(np.hypot(*(p[1:]-p[:-1]).T)))]; return CubicSpline(t,p,bc_type='periodic' if closed else 'natural')(np.linspace(0,t[-1],n))
# 帯の並び(2つで1行): 0 白目 まつ毛 / 1 目じりの折れ 目頭の毛 / 2 下まつ毛 その枝 / 3 二重の線 まゆ / 4 光1 光2(ひとみの中心から) / 5 口の線 口の中 / 6 歯 舌 / 7 食いしばり 眉間 / 8 鼻の影 鼻の線 / 9 まぶたの上の陰 しわ / 10 傷など(左右べつ) 下くちびるの下の線
RX=dict(eye=(0,170),hl=(-45,45),mouth=(-75,75),nose=(-34,34),all=(-170,170)); ROW=[('eye','white'),('eye','lash'),('eye','hook'),('eye','prong'),('eye','under'),('eye','twig'),('eye','fold'),('eye','brow'),('hl','hl1'),('hl','hl2'),('mouth','lip'),('mouth','hole'),('mouth','teeth'),('mouth','tongue'),('mouth','clench'),('mouth','frown'),('nose','nshade'),('nose','nline'),('eye','lid'),('eye','crease'),('all','mark'),('all','low')]
A=lambda p:np.array(p,float)
def line(p,w,n=120):       # 太さの変わる線を、閉じた形にする
    q=sp(p,n); t=np.linspace(0,1,n); w=crv(list(zip(np.linspace(0,1,len(w)),w)))(t)/2; d=np.gradient(q,axis=0); d/=np.hypot(*d.T)[:,None]; m=np.stack([-d[:,1],d[:,0]],-1)*w[:,None]; return np.vstack([q+m,(q-m)[::-1]])
def cut(p,n=2):            # 角を少しだけ落とす
    p=A(p)
    for _ in range(n): q=np.roll(p,-1,0); p=np.stack([p*.82+q*.18,p*.18+q*.82],1).reshape(-1,2)
    return p
def grow(p,w):             # 閉じた形を外へ w ふとらせる
    p=A(p); d=np.roll(p,-1,0)-np.roll(p,1,0); d/=np.maximum(np.hypot(*d.T),1e-6)[:,None]; m=np.stack([d[:,1],-d[:,0]],-1); s=np.sign(np.sum(p[:,0]*np.roll(p[:,1],-1)-p[:,1]*np.roll(p[:,0],-1))); return p+m*s*np.broadcast_to(w,len(p))[:,None]
def band(poly,rng):        # 形 → x ごとの (下, 上)。外では上下を逆にして、消えた帯にする
    xs=np.linspace(*rng,N); lo,hi=np.full(N,np.inf),np.full(N,-np.inf)
    for one in (poly if isinstance(poly,list) else [poly]):   # 形がいくつかあれば、まとめて1行に入れる
        p=A(one); q=np.roll(p,-1,0)
        for (x0,y0),(x1,y1) in zip(p,q):
            if x0==x1: continue
            i=(xs>=min(x0,x1))&(xs<=max(x0,x1)); y=y0+(xs[i]-x0)/(x1-x0)*(y1-y0); lo[i]=np.minimum(lo[i],y); hi[i]=np.maximum(hi[i],y)
    k=np.nonzero(hi>=lo)[0]; mid=np.where(hi>=lo,lo+np.where(hi>=lo,hi-lo,0)/2,0.); j=k[np.abs(np.arange(N)[:,None]-k).argmin(1)]; o=hi<lo; d=np.minimum(np.abs(xs-xs[j])*1.2+.3,6)/2; return np.stack([np.where(o,mid[j]+d,lo),np.where(o,mid[j]-d,hi)],-1)
def none(y): return np.stack([np.full(N,y+.6),np.full(N,y-.6)],-1)
# ---- 目 ---- ふだんの形を、表情ごとの決まりで上下に動かす
UP=[(41,5.5),(51,14),(64,20.5),(82,24),(104,24.5),(121,21),(133,13.5),(145,3)]; DN=[(144,3),(137,-2.5),(132.5,1),(127.5,7),(118,12),(104,14),(86,14),(67,12),(55,8.5),(42,4.5)]
TOP=[(50,2),(54,8.5),(66,12.5),(86,14.5),(104,14.5),(119,12),(128,6.5),(132,-.5)]; LOW=[(132,-.5),(129,-8),(119,-16),(102,-20),(84,-20.5),(66,-19),(54,-14),(49.5,-6),(50,2)]
HOOK=([(143,3),(137,-4),(131,-12)],[3,4.5,0]); PRONG=([(38,3),(46,12),(58,19)],[0,2,2]); UNDER=([(60,-19.5),(74,-21.5),(92,-22.5),(108,-22),(121,-18.5)],[0,2,2.8,2.8,0]); TWIG=([(108,-22),(119,-24),(125,-24)],[0,1.4,0]); FOLD=([(43,25),(59,33),(82,37.5),(106,38),(124,34),(139,27)],[0,1.8,2.2,2.2,1.8,0])
HL1=[(-26,11),(-17,13.5),(0,14),(-1.5,6.5),(-8.5,-1.5),(-15,1.5),(-24,1)]; HL2=[(9,13),(18,11.5),(17,4.5),(13,2.5),(8.5,7.5)]
WING=line([(130,8),(141,15),(149,18)],[7,4,0])          # 目じりのまつ毛のはね
cv=lambda k,v:crv(K[k]) if K[k] else (lambda x:np.full(np.shape(x),float(v)))
UPx,LOx,EOx,BOx=cv('up',1),cv('lo',1),cv('eo',0),cv('bo',0)
EX_=lambda x:92+K['gap']+(x-92)*K['ew']
def EY(x,y): return y*K['eh']*np.where(y>0,UPx(x),LOx(x))+K['et']*(x-92)/50+EOx(x)          # まぶたの形: 上と下を、x ごとに別々に伸び縮みさせる
def own(d):                # 人ごとの目とまゆの形へ
    o={}
    for k,s in d.items():
        if s is None or k in ('hl1','hl2'): o[k]=s if s is None else A(s)*K['ir']; continue
        if (k in ('under','twig') and not K['ul']) or (k=='fold' and K['fold'] is None): o[k]=None; continue
        L=s if isinstance(s,list) else [s]
        if k=='hook' and K['wing']: L=L+[WING]
        R=[]
        for q in L:
            q=A(q); x,y=q[:,0],q[:,1]
            R.append(np.stack([92+K['gap']+(x-92)*K['bl'],y+K['by']+K['ba']*(x-60)/60+BOx(x)] if k=='brow' else [EX_(x),EY(x,y)+(K['fold'] if k=='fold' else 0)],-1))
        o[k]=R
    return o
thick=lambda w:np.interp(np.linspace(0,1,10),np.linspace(0,1,len(w)),w)*K['bt']*(np.interp(np.linspace(0,1,10),np.linspace(0,1,len(K['bp'])),K['bp']) if K['bp'] else 1)          # まゆの太さ。bp: まゆ頭からまゆ尻までの、太さの割合
def eye(u,l,brow,bw,hl=(1,1,0,0),fold=None):   # u: 上まぶたの動かし方 (x,y)→y   l: 下まぶた
    U=lambda P:[(x,u(x,y)) for x,y in P]; L=lambda P:[(x,l(x,y)) for x,y in P]; H=lambda P:[(x*hl[0]+hl[2],y*hl[1]+hl[3]) for x,y in P]; M=lambda P:[(x,u(x,y) if y>0 else l(x,y)) for x,y in P]
    return own(dict(white=np.vstack([sp(U(TOP)),sp(M(LOW))]),lash=np.vstack([sp(U(UP)),sp(M(DN),90)]),hook=line(M(HOOK[0]),HOOK[1]),prong=line(U(PRONG[0]),PRONG[1]),under=line(L(UNDER[0]),UNDER[1]),twig=line(L(TWIG[0]),TWIG[1]),fold=line([(x,(fold or u)(x,y)) for x,y in FOLD[0]],FOLD[1]),brow=line(brow,thick(bw)),hl1=cut(H(HL1)),hl2=cut(H(HL2))))
BW=[.6,3.6,6.8,8.6,8.2,6.8,5,3.4,2,.8]; same=lambda x,y:y
E={}
E['calm']=eye(same,same,[(25,37),(43,42.5),(69,47.5),(98,51),(126,53),(149,51.5)],BW)
E['smile']=eye(lambda x,y:y*.99+.5,lambda x,y:y*.70+2.*np.sin(np.pi*np.clip((x-50)/82,0,1)),[(31,53),(48,58),(72,63),(103,65.5),(132,63.5),(156,55)],BW)
E['angry']=eye(lambda x,y:y*.85-1.5-6.5*np.clip((100-x)/55,0,1),lambda x,y:y*.97,[(13,28),(27,29),(42,33.5),(60,43),(82,51),(107,57),(130,60),(154,60)],[2,8.4,10.4,10,8.8,7.2,5.4,3.6,2,.8],(1,.86,0,-2.5))
E['surprise']=eye(lambda x,y:y*1.42+3*np.sin(np.pi*np.clip((x-41)/104,0,1)),lambda x,y:y*1.38-2*np.sin(np.pi*np.clip((x-50)/82,0,1)),[(28,74),(48,81),(78,84.5),(108,84),(134,80),(155,73)],BW,(1.08,1.2,0,4),lambda x,y:y*1.1+10)
# つらい: もとの絵のまゆは平らだが、不機嫌に見えるので、内側を上げた(作者の了解ずみ)
E['pain']=eye(lambda x,y:np.where(y>0,np.minimum(y*.66,y-5*np.clip(y/12,0,1))-.5,y),lambda x,y:y*.9+.5,[(20,62),(33,61),(54,55.5),(84,49),(116,43.5),(148,35)],[2,7.4,9.2,9,8,6.6,5,3.4,1.8,.8],(1,.66,0,-2.),lambda x,y:y*.86)
# 閉じた目: まつ毛が下まぶたの線まで下りて、下向きの弓なりになる
CL=lambda x:-20+15*np.abs((x-88)/56)**2.1
E['closed']=E['calm']|own(dict(white=None,lash=line([(x,CL(x)) for x in (40,52,66,82,98,114,130,147)],[0,4,6.2,7,7,6.4,5,0]),hook=None,prong=line([(44,CL(44)),(54,CL(54)+1.5),(64,CL(64)+1.5)],[0,1.5,1]),under=line([(66,-20),(80,-22),(92,-22.5),(106,-21.5),(118,-18)],[0,1,1,1,0]),twig=line([(108,-22),(118,-25),(124,-26)],[0,1.4,0]),fold=line([(50,6),(68,1),(90,-1),(110,0),(128,5)],[0,1.6,2,1.6,0]),brow=line([(25,35.5),(43,41),(69,46),(98,49.5),(126,51.5),(149,50)],thick(BW))))
GL=lambda x:3-19*np.abs((x-90)/54)**2                    # うれしくて閉じた目: 上向きの弓なり
E['glad']=E['smile']|own(dict(white=None,lash=line([(x,GL(x)) for x in (38,50,66,82,98,114,130,144)],[0,4.5,6.6,7.4,7.4,6.6,4.8,0]),hook=None,prong=None,under=None,twig=None,fold=line([(56,20),(74,26),(94,28),(114,25),(130,18)],[0,1.4,1.8,1.4,0])))
E['sad']=eye(lambda x,y:np.where(y>0,y*.84-3*np.clip((x-70)/60,0,1),y),lambda x,y:y*.95,[(22,60),(36,59.5),(57,55),(86,50),(118,46),(148,40)],BW,(1,.9,0,-1),lambda x,y:y*.92)
E['talk']=dict(E['calm'])
IR=dict(calm=(88,0,29,26.5),smile=(88,0,29,26.5),angry=(88,-1.5,28.5,26),surprise=(88,-1,29.5,30),pain=(88,-2,28.5,25.5),closed=(88,-8,29,26.5),glad=(88,0,29,26.5),sad=(88,-1,28.5,26),talk=(88,0,29,26.5),shout=(88,-1.5,28.5,26))   # ひとみ: 中心, 半径
# ---- 口 ----
Y=-136.
def mouth(hole,ink,teeth=None,tongue=None,clench=None,frown=None): h=sp(hole,160,True); return dict(hole=h,lip=grow(h,ink if np.isscalar(ink) else np.interp(np.linspace(0,1,160),np.linspace(0,1,len(ink)),ink)),teeth=teeth,tongue=tongue,clench=clench,frown=frown)
E['calm'].update(lip=line([(-41,-132),(-37,-135),(-20,-136),(0,-136.8),(20,-137),(39,-135.6),(44,-132)],[2.5,3.4,2,1.6,2,3.4,2.5]),hole=None,teeth=None,tongue=None,clench=None,frown=None)
E['closed'].update({k:E['calm'][k] for k in ('lip','hole','teeth','tongue','clench','frown')})
E['smile'].update(mouth([(-48,-133),(-30,-134.5),(0,-135.5),(30,-135.5),(49,-134),(43,-150),(31,-165),(14,-174.5),(0,-176.5),(-14,-175),(-31,-165.5),(-43,-150)],1.5,
  sp([(-41,-136.5),(-20,-137),(0,-137.6),(20,-137.6),(42,-136.5),(34,-146),(18,-151),(0,-152.5),(-17,-151),(-33,-146)],120,True),sp([(-35,-164),(-22,-158.5),(-4,-156.5),(8,-157),(24,-159.5),(35,-164),(20,-173),(0,-176),(-20,-173)],120,True)))
E['angry'].update(mouth(cut([(-47,-147),(-45,-139.5),(-36,-137.5),(0,-135),(25,-132.5),(37,-134),(44,-142),(48,-158),(46,-165.5),(38,-166),(0,-164),(-36,-165),(-45,-163),(-48,-156)],2),2.,
  cut([(-45,-147),(-43,-141),(-35,-139.5),(0,-137),(25,-134.5),(36,-136),(42,-143),(46,-157),(44,-163.5),(37,-164),(0,-162),(-35,-163),(-43,-161),(-46,-155)],2),None,[line([(-46,-151.5),(-36,-151.8),(-24,-151)],[2,1.4,0]),line([(22,-150.5),(34,-151.5),(45,-152)],[0,1.4,2])],[line([(-15,41),(-10,35),(-8,27)],[0,1.8,0]),line([(3,38),(5,31),(11,24)],[0,1.8,0])]))
# 叫ぶ口: 上の歯が見える、下へ大きくあいた形
E['shout']=E['angry']|{}
E['shout'].update(mouth([(-31,-139),(-22,-132.5),(-6,-131),(10,-131.5),(25,-134),(33,-142),(36,-158),(31,-174),(17,-183),(0,-185),(-17,-183),(-30,-173),(-35,-157)],[2.4,1.8,1.4,1.4,1.8,2.2,2.,2.2],sp([(-28,-139),(-20,-134),(0,-133),(22,-135),(30,-142),(20,-145),(0,-146),(-18,-144.5)],120,True),sp([(-24,-172),(-14,-164),(0,-161.5),(14,-164),(26,-172),(16,-181),(0,-183.5),(-16,-181)],120,True),None,E['angry']['frown']))
E['glad'].update({k:E['smile'][k] for k in ('lip','hole','teeth','tongue','clench','frown')})
E['sad'].update(lip=line([(-36,-141.5),(-28,-138.5),(-12,-136),(6,-136),(24,-138),(35,-141.5)],[1.6,3,2.4,1.8,2.8,1.6]),hole=None,teeth=None,tongue=None,clench=None,frown=None)
E['talk'].update(mouth([(-27,-134),(-12,-133),(4,-133),(20,-133.5),(28,-135),(23,-146),(11,-153),(-4,-154),(-18,-149)],1.5,sp([(-20,-134.5),(0,-134),(21,-135),(14,-139),(0,-140),(-13,-139)],80,True),sp([(-17,-150),(-4,-146.5),(12,-148),(9,-153.5),(-4,-154)],80,True)))
E['surprise'].update(mouth([(-25,-134),(-14,-130),(4,-129.5),(17,-133),(24,-147),(25,-164),(19,-177),(3,-182),(-13,-181),(-24,-172),(-28,-153)],1.7,None,sp([(-26,-160),(-15,-152),(-1,-150),(12,-152),(24,-159),(19,-175),(3,-181.5),(-13,-180)],120,True)))
E['pain'].update(mouth(cut([(-34,-154.5),(-31,-150),(0,-150.5),(22,-152),(28,-156),(28,-161),(23,-162.5),(0,-161),(-30,-160.5),(-34,-158.5)],2),2.,cut([(-31,-154.5),(-29,-151.5),(0,-152),(21,-153.5),(25,-156),(25,-160),(21,-161),(0,-159.5),(-28,-159),(-31,-157.5)],2),None,None,[line([(-9,60),(-6.5,53),(-7.5,45)],[0,1.6,0]),line([(8,58),(5.5,51),(7,43)],[0,1.6,0])]))
MID=dict(fold=30,mark=-60,low=-160,hole=Y,teeth=Y-1,tongue=Y-2,clench=-151,frown=36,white=-20,hook=-8,under=-22,twig=-24,prong=10,crease=-100,nshade=-90,nline=-98,lid=30)
JAW=dict(calm=0,smile=.45,angry=.45,surprise=1.,pain=.15,closed=0,glad=.45,sad=0,talk=.3,shout=.95)      # あごの下がり
# 表情で動かないもの。鼻は描き方が人ごとにちがう(dot 鼻先の影だけ, bridge 鼻すじの線, wide 小鼻まで, tiny 点)
NOSE=dict(dot=([sp([(1,-74),(-7,-86),(-10.5,-96),(-5,-102),(1,-108),(1.5,-92)],60,True)],[line([(1.5,-88),(.5,-98),(2,-108)],[0,2.6,1.2])]),
    bridge=([sp([(3,-52),(-3,-72),(-12,-94),(-9,-103),(0,-109),(6,-104),(5,-80)],60,True)],[line([(11,-56),(8.8,-66),(8.4,-76),(10,-90)],[0,1.5,1.8,0]),line([(-13,-96),(-8,-105),(0,-109),(6,-107)],[0,2.4,2.6,0])]),
    wide=([sp([(-20,-96),(-12,-105),(0,-110),(12,-105),(20,-96),(10,-101),(0,-103),(-10,-101)],80,True)],[line([(-25,-88),(-23,-99),(-14,-103)],[0,2.8,0]),line([(-9,-106),(0,-110),(9,-106)],[0,2.8,0]),line([(14,-103),(23,-99),(25,-88)],[0,2.8,0])]),
    tiny=([sp([(-5,-98),(0,-95),(5,-98),(3,-103),(-3,-103)],50,True)],[line([(-4,-102.5),(0,-104),(4,-102.5)],[0,1.8,0])]),
    sharp=([sp([(2,-60),(-8,-90),(-12,-99),(-3,-104),(3,-110),(4,-90)],60,True)],[line([(-11,-99),(-4,-104),(3,-110)],[0,2.4,0])]))
NS,NL=NOSE[K['nz']]; LID=[sp([(28,31),(42,38),(62,41),(54,32),(43,22),(35,9),(30,19)],60,True)]; LID=[np.stack([EX_(q[:,0]),q[:,1]+EOx(q[:,0])],-1) for q in LID]
# 顔の線。crease は左右同じ、mark は片側だけ
dots=lambda P,r=1.9:[np.stack([x+r*np.cos(np.linspace(0,6.283,14)),y+r*np.sin(np.linspace(0,6.283,14))],-1) for x,y in P]
CREASE=dict(cheek=[line([(42,-88),(52,-99),(61,-115)],[0,2.2,0])],aged=[line([(40,-88),(51,-100),(58,-118)],[0,2.2,0]),line([(62,-32),(76,-36),(91,-35)],[0,2.,0])],freckle=dots([(34,-58),(44,-49),(52,-62),(62,-53),(71,-63),(81,-54)]),hollow=[line([(120,-80),(111,-100),(95,-122)],[0,2.4,0])])
MARK=dict(scar=[line([(-122,-46),(-110,-62),(-97,-86)],[0,4.,0])],mole=dots([(63,-128)],2.4))
SKN=K['skin'] or []; CR=sum([CREASE[k] for k in SKN if k in CREASE],[]) or None; MK=sum([MARK[k] for k in SKN if k in MARK],[]) or None
LW=[line([(-16*K['lip'],-155),(0,-157.5),(16*K['lip'],-155)],[0,2.6,0])] if K['lip'] else None          # 下くちびるの下の線
for k in EX: E[k].update(nshade=NS,nline=NL,lid=LID,crease=CR,mark=MK,low=LW)
MW=('lip','hole','teeth','tongue','clench')
def mouthy(q): q=A(q); u=q[:,0]/42; return np.stack([q[:,0]*K['mw'],q[:,1]+K['mc']*u*u+K['ms']*u],-1)          # 口: 幅, 口角の上がり, 片側だけの上がり
def table():
    T=np.zeros((len(EX),len(ROW),N,2)); 
    for i,k in enumerate(EX):
        for j,(r,n) in enumerate(ROW):
            s=E[k][n]; s=[mouthy(q) for q in (s if isinstance(s,list) else [s])] if s is not None and n in MW else s; b=none(MID[n]) if s is None else band(s,RX[r])
            if n=='white' and s is None: x=np.linspace(*RX[r],N); c=EY(92+(x-92-K['gap'])/K['ew'],(GL if k=='glad' else CL)(92+(x-92-K['gap'])/K['ew'])); b=np.stack([c+1,c-1],-1)
            if n=='lash' and K['lash']!=1: b=b+np.stack([0*b[:,0],np.maximum(b[:,1]-b[:,0],0)*(K['lash']-1)],-1)
            T[i,j]=b+(150 if r=='mouth' and n!='frown' else 0)
    return T.reshape(len(EX),len(ROW)//2,2,N,2).transpose(0,1,3,2,4).reshape(len(EX),len(ROW)//2,N,4)   # 表情, 行, x, (下,上,下,上)
def info(): return dict(n=N,rows=len(ROW)//2,names=EX,iris=[[float(EX_(IR[k][0])),float(IR[k][1]*K['eh']+K['et']*(IR[k][0]-92)/50+EOx(IR[k][0])+K['iy']),IR[k][2]*K['ir'],IR[k][3]*K['ir']] for k in EX],jaw=[JAW[k] for k in EX],side=round(.30/(K['eh']*float(UPx(92.)+LOx(92.))/2)**1.6,3))
