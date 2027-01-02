# 座標: 目の高さが y=0、前が +z、右手(見る人の右)が +x。正面の絵の 1px が 1
import numpy as np, os
from people import FACE; NAME=os.environ.get('FACE','hero'); K=dict(jaw=0,chin=0,cheek=0,nose=1,neck=1,wide=1,vy=None,wc=None,pf=None,nb=None,gap=0,ew=1,eh=1,et=0,up=None,lo=None,eo=None,lash=1,ul=1,wing=0,fold=0,ir=1,iy=0,by=0,bt=1,ba=0,bl=1,bo=None,bp=None,nz='dot',mw=1,mc=0,ms=0,lip=0,skin=None)|FACE[NAME]
from scipy.interpolate import PchipInterpolator as PC, CubicSpline
from scipy.ndimage import gaussian_filter, map_coordinates
A=lambda *a:np.array(a,float)
unit=lambda v:v/np.maximum(np.linalg.norm(v,axis=-1,keepdims=True),1e-9)
def crv(t): k=sorted(t); f=PC([a for a,_ in k],[b for _,b in k],extrapolate=False); lo,hi=k[0],k[-1]; return lambda y:np.where(np.asarray(y)<=lo[0],lo[1],np.where(np.asarray(y)>=hi[0],hi[1],f(np.clip(y,lo[0],hi[0]))))
# 見る向き: (回す角, 中心のpx, 目の高さのpx, 1pxの長さ)
VIEW=dict(f=(8.5,441,537,1.),q=(25,437,523,1.),s=(90,430,485,1.111),b=(180,412,493,1.04))
def ray(v,px,py):
    a,cx,ey,s=VIEW[v]; a=np.radians(a); r=A(np.cos(a),0,-np.sin(a)); d=A(np.sin(a),0,np.cos(a)); return r*(px-cx)*s+A(0,(ey-py)*s,0),d
# ---- 顔 ----
P=crv([(250,186),(215,207),(187,220),(167,227),(117,238),(61,241),(25,236),(0,230),(-17,229),(-34,235),(-50,244.5),(-64,255),(-76,265),(-84,271),(-89,271),(-95,265.5),(-102,257.5),(-109,251.5),(-118,248),(-127,247),(-136,243),(-146,241.5),(-160,233),(-189,223),(-210,219),(-220,214),(-227,206),(-231,196)])   # まん中の線(横顔)。鼻は、もとの絵より短くした(作者の了解ずみ)
B=crv([(250,186),(215,207),(187,220),(167,227),(117,238),(61,240),(25,233),(0,225),(-17,223),(-50,228),(-80,234),(-117,239),(-146,238),(-160,231),(-189,222),(-210,218),(-220,214),(-227,206),(-231,196)])            # 鼻と口をのぞいた線
W=crv([(250,132),(187,148),(117,155),(61,157),(0,156),(-40,155),(-83,150),(-103,143),(-123,133),(-143,120),(-163,103),(-183,84),(-203,62),(-213,49),(-221,35),(-227,21),(-231,7)])
ZW=crv([(250,10),(60,20),(0,25),(-83,40),(-103,46),(-123,54),(-143,66),(-163,83),(-183,108),(-203,142),(-216,172),(-225,188),(-231,194)])
SG=crv([(30,16),(0,11),(-40,11),(-66,13),(-78,15),(-90,17),(-110,20),(-126,24),(-146,26),(-170,30)])
def faceP(t,y,eye=1.):          # t: -90..90 度。eye=0 は目のくぼみを付けない形(陰を付けるときの面の向きに使う)
    t=np.radians(t); w,zw,b,p=W(y),ZW(y),B(y),P(y); s,c=np.sin(t),np.clip(np.cos(t),0,1)
    x=w*np.sign(s)*np.abs(s)**.84; z=zw+(b-zw)*c**.72
    z=z+(p-b)*np.exp(-np.abs(x/SG(y))**1.7)
    # 目のくぼみ、ほほ
    z=z-9*np.exp(-((np.abs(x)-92)/42)**2-((y-2)/30)**2)*c**.5+5*np.exp(-((np.abs(x)-88)/40)**2-((y+72)/34)**2)*c**.5
    # 目のまわりは平たくする: 目頭を鼻すじより奥へ入れる。丸いままだと、斜めから見たとき奥の目が細くつぶれる
    z=z-eye*22*np.exp(-np.abs((np.abs(x)-54)/27)**2.4-((y-2)/40)**2)
    return np.stack([x,np.broadcast_to(y,x.shape)*1.,z],-1)
VY=lambda:crv([(-30,-30),(-62,-30+(K['vy'][0]+30)*32/70*1.0),(-100,K['vy'][0]),(-136,K['vy'][1]),(-231,K['vy'][2])]) if K['vy'] else (lambda y:y)
sm01=lambda t:np.clip(t,0,1)**2*(3-2*np.clip(t,0,1))
def morph(p):                   # 人ごとの顔のちがいを、主人公の顔を動かして作る
    p=np.array(p,float); x,y,z=p[:,0],p[:,1].copy(),p[:,2]; g=lambda c,w:np.exp(-((y-c)/w)**2); f=np.clip((z+40)/80,0,1); fj=f*np.where(y<-130,np.clip((z-ZW(y)+34)/26,0,1),1)          # f: 耳より前だけ  fj: あごだけ(首は広げない)
    dz=-(1-K['nose'])*(P(y)-B(y))*np.exp(-np.abs(x/SG(y))**1.7)*(z>60)*((y<20)&(y>-118))
    if K['nb']: dz=dz+crv(K['nb'])(y)*np.exp(-np.abs(x/SG(y))**1.7)*(z>60)           # 鼻すじの形
    if K['pf']: dz=dz+crv(K['pf'])(y)*np.exp(-(x/62)**2)*np.clip((z-60)/60,0,1)       # ひたい・あごの出入り
    p[:,2]=z+dz
    p[:,0]=x*(1+(K['wide']-1)*f)*(1+K['cheek']*g(-70,45)*f)*(1+K['jaw']*g(-165,48)*fj)*(1+K['chin']*sm01((-y-150)/81)*fj*(y>-232))*(1+(crv(K['wc'])(y)-1)*fj*(y>-232) if K['wc'] else 1)
    zs=np.clip((ZW(y)-8-p[:,2])/45,0,1); n=np.clip((-y-150+90*zs)/(90+25*zs),0,1)*(1-f*(1-zs)*np.clip((y+264)/32,0,1)); k=1+(K['neck']-1)*n*(3-2*n)*n; p[:,0]*=k; p[:,2]=np.where(n>0,8+(p[:,2]-8)*k,p[:,2])
    p[:,2]-=np.interp(-y,[212,250,285,305,350],[0,12,32,46,64])*(.3+.7*np.clip((p[:,2]+70)/130,0,1))          # 首の下は後ろへ: 服のえりの中におさめる
    p[:,1]=np.where(y<-30,VY()(np.maximum(y,-231))+np.minimum(y+231,0),y); return p
# ---- 髪の大きなかたまり ----
def table(w,zf,zb,n=2.1,top=400,bot=-205,O=A(0,60,0),sm=3):
    az=np.radians(np.arange(0,360,3)); el=np.radians(np.arange(-90,91,3)); a,e=np.meshgrid(az,el,indexing='ij'); d=np.stack([np.cos(e)*np.sin(a),np.sin(e),np.cos(e)*np.cos(a)],-1)
    lo,hi=np.zeros(a.shape),np.full(a.shape,600.)
    for _ in range(30):
        m=(lo+hi)/2; p=O+d*m[...,None]; y=p[...,1]; f,b=zf(y),zb(y); c=(f+b)/2; r=np.where(p[...,2]>c,f-c,c-b); g=(np.abs(p[...,0])/np.maximum(w(y),1e-3))**n+(np.abs(p[...,2]-c)/np.maximum(r,1e-3))**n
        i=(g<1)&(y<top)&(y>bot); lo=np.where(i,m,lo); hi=np.where(i,hi,m)
    R=(lo+hi)/2; R[:,0]=R[:,0].mean(); R[:,-1]=R[:,-1].mean(); E=np.concatenate([np.roll(R[:,1:6][:,::-1],60,0),R,np.roll(R[:,-6:-1][:,::-1],60,0)],1); return gaussian_filter(E,sm/3,mode=('wrap','nearest'))[:,5:-5]
O=A(0,60,0)
SW=crv([(396,0),(386,72),(365,130),(334,176),(287,215),(240,236),(190,247),(140,249),(87,243),(37,227),(-13,200),(-63,166),(-113,134),(-163,90),(-205,40)])
SF=crv([(396,-10),(385,58),(360,124),(325,186),(271,248),(205,290),(150,304),(94,306),(40,297),(-13,270),(-63,172),(-113,58),(-163,-40),(-205,-110)])
SB=crv([(396,-20),(379,-90),(336,-158),(281,-212),(216,-250),(128,-276),(72,-276),(0,-260),(-60,-234),(-110,-211),(-163,-190),(-205,-168)])
SHELL=table(SW,SF,SB)
KW=crv([(268,0),(258,100),(250,139),(225,148),(187,155),(117,163),(0,163),(-83,150),(-150,110),(-205,90)]); KF=crv([(268,-10),(258,150),(250,194),(225,210),(187,228),(117,246),(61,250),(0,235),(-83,200),(-205,60)]); KB=crv([(268,-30),(252,-110),(200,-180),(117,-215),(0,-210),(-83,-170),(-150,-125),(-205,-105)])
SKULL=table(KW,KF,KB,top=268,sm=1.5)
def envelope(w,f,b,bot=-205): SHELL[:]=table(crv(w),crv(f),crv(b),bot=bot)          # 髪型ごとの、髪の大きなかたまり
def nape(b): SKULL[:]=table(KW,KF,crv(b),top=268,sm=1.5)          # えりあしが見える髪型: 地の頭の後ろを、首へつなぐ
def Rt(T,d):
    a=np.degrees(np.arctan2(d[...,0],d[...,2]))%360/3; e=(np.degrees(np.arcsin(np.clip(d[...,1],-1,1)))+90)/3
    Q=np.concatenate([T[-4:],T,T[:4]],0); return map_coordinates(Q,[a+4,e],order=3,mode='nearest')
def lev(p): q=p-O; r=np.linalg.norm(q,axis=-1); return r-Rt(SHELL,q/np.maximum(r,1e-6)[...,None])
def put(p,l): d=unit(p-O); return O+d*(Rt(SHELL,d)+l)[...,None]
def snorm(p,h=4.):              # かたまりの面の向き
    d=unit(p-O); u=unit(np.cross(d,np.broadcast_to(A(.01,1,.02),d.shape))); v=np.cross(u,d); k=.06; q=lambda e:put(O+e*100,0.)
    return unit(np.cross(q(d+v*k)-q(d-v*k),q(d+u*k)-q(d-u*k)))*1.
if (snorm(A(0,0,300)[None])[0]@A(0,0,1))<0: _s=snorm; snorm=lambda p:-_s(p)
def hit(v,px,py,l=0.):          # 絵の上の点を、かたまりの面(+l)にのせる。外なら輪郭の奥行きに置く
    o,d=ray(v,px,py); t=np.arange(520,-520,-4.); q=o+d*t[:,None]; f=lev(q)-l; i=np.nonzero(f<0)[0]
    if len(i) and i[0]>0:
        a,b=t[i[0]-1],t[i[0]]
        for _ in range(12):
            m=(a+b)/2
            if lev((o+d*m)[None])[0]-l<0: b=m
            else: a=m
        return o+d*b
    return o+d*t[np.argmin(f)]
# ---- 網 ----
class Mesh:                     # nu: 面の横の点の数。遠目の形(1つおき・3つおき)を作るのに使う
    def __init__(s): s.P,s.N,s.U,s.X,s.F,s.R,s.n=[],[],[],[],[],[],0
    def add(s,p,n,uv,x,f,nu=None,close=True,steps=((2,2),(4,4))):
        i=np.arange(len(p)); R=[]
        for su,sv in steps:
            if nu is None: R.append(i); continue
            nv=len(p)//nu; v,u=i//nu,i%nu; u2=np.where((u==nu-1)&(not close),u,u-u%su); v2=np.where(v>=nv-1,np.minimum(v,nv-1),v-v%sv); R.append(np.where(i<nu*nv,v2*nu+u2,i))
        s.P.append(p); s.N.append(n); s.U.append(uv); s.X.append(x); s.F.append(f+s.n); s.R.append(np.stack(R,-1)+s.n); s.n+=len(p)
    def get(s): return [np.concatenate(a) for a in (s.P,s.N,s.U,s.X,s.F)]
    def levels(s):                 # 面の表を、近く・中・遠くの3つ
        F=np.concatenate(s.F); R=np.concatenate(s.R); o=[F]
        for k in range(R.shape[1]): g=R[F,k]; o.append(g[(g[:,0]!=g[:,1])&(g[:,1]!=g[:,2])&(g[:,0]!=g[:,2])])
        return o
def grid(nu,nv,close=False):    # 頂点は v*nu+u
    u=np.arange(nu if close else nu-1); v=np.arange(nv-1); u,v=np.meshgrid(u,v); a=v*nu+u; b=v*nu+(u+1)%nu; c=a+nu; d=b+nu; return np.concatenate([np.stack([a,b,d],-1).reshape(-1,3),np.stack([a,d,c],-1).reshape(-1,3)])
def vnorm(p,f):
    n=np.zeros_like(p); g=np.cross(p[f[:,1]]-p[f[:,0]],p[f[:,2]]-p[f[:,0]])
    for i in range(3): np.add.at(n,f[:,i],g)
    return unit(n)
