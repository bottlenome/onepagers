# 3Dの頭をぐるっと回し、はみ出した毛とアゴ先と鼻を測る: python measure.py make.mjsの出力先 [見本.vrm ...] [--draw 絵の入ったフォルダ]
import json, os, struct, sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import numpy as np
from PIL import Image, ImageDraw
from scipy import ndimage as nd
from multiprocessing import Pool
K=1.                                                    # 1目もり = 絵の1px。目からアゴ先まで 231 にそろえる
E0=231.
def ours(d):
    import geo
    m=json.load(open(os.path.join(d,'m.json'))); b=open(os.path.join(d,'m.bin'),'rb').read()
    g=lambda k,w,t: np.frombuffer(b,t,m[k][w][1],m[k][w][0]).reshape(-1,m[k][w][2])
    t=np.linspace(-90,90,91); y=np.linspace(200,-231,216); tt,yy=np.meshgrid(t,y); p=geo.faceP(tt.ravel(),yy.ravel()); f=geo.grid(91,216)
    return dict(hair=(g('hair','p','<f4'),g('hair','f','<u4').astype(int)),head=(g('skin','p','<f4'),g('skin','f','<u4').astype(int)),face=(p,f))
def vrm(path):
    b=open(path,'rb').read(); L=struct.unpack('<I',b[12:16])[0]; g=json.loads(b[20:20+L]); B=b[28+L:]
    def acc(i):
        a=g['accessors'][i]; v=g['bufferViews'][a['bufferView']]; t={5126:'<f4',5125:'<u4',5123:'<u2',5121:'u1'}[a['componentType']]; n={'SCALAR':1,'VEC2':2,'VEC3':3,'VEC4':4}[a['type']]; o=v.get('byteOffset',0)+a.get('byteOffset',0); w=np.dtype(t).itemsize*n; st=v.get('byteStride',w)
        if st==w: return np.frombuffer(B,t,a['count']*n,o).reshape(-1,n)
        return np.stack([np.frombuffer(B,t,n,o+i*st) for i in range(a['count'])])
    parts=dict(hair=[],face=[],iris=[])
    for me in g['meshes']:
        for p in me['primitives']:
            n=g['materials'][p['material']].get('name',''); k='hair' if 'HAIR' in n else 'face' if 'Face_00_SKIN' in n else 'iris' if 'EyeIris' in n else None
            if k: parts[k].append((acc(p['attributes']['POSITION']).astype(float),acc(p['indices']).reshape(-1,3).astype(int)))
    def cat(l):
        P,F,n=[],[],0
        for p,f in l: P.append(p); F.append(f+n); n+=len(p)
        return np.concatenate(P),np.concatenate(F)
    h,f,i=cat(parts['hair']),cat(parts['face']),cat(parts['iris']); u=lambda q:q[0][np.unique(q[1])]
    e=u(i).mean(0); fz=np.sign(e[2]-u(f)[:,2].mean()); front=u(f)[np.abs(u(f)[:,0])<.01]; chin=front[front[:,2]*fz>(e[2]*fz-.06)][:,1].min(); s=E0/(e[1]-chin); cz=u(f)[:,2].mean()
    T=lambda q:(np.stack([(q[0][:,0])*fz,(q[0][:,1]-e[1]),(q[0][:,2]-cz)*fz],-1)*s,q[1])
    return dict(hair=T(h),head=T(f),face=T(f))
S=1000; OX,OY=500,560                                    # 画面の中の、頭のまん中と目の高さ
def mask(ms,yaw,pitch=0):
    a,c=np.radians(yaw),np.radians(pitch); im=Image.new('L',(S,S)); d=ImageDraw.Draw(im)
    for p,f in ms:
        x=p[:,0]*np.cos(a)-p[:,2]*np.sin(a); z=p[:,0]*np.sin(a)+p[:,2]*np.cos(a); y=p[:,1]*np.cos(c)-z*np.sin(c); q=np.stack([OX+x,OY-y],-1)
        for t in q[f].reshape(-1,6).tolist(): d.polygon(t,fill=255,outline=255)
    return np.asarray(im)>0
yy_,xx_=np.mgrid[-24:25,-24:25]; DISK=xx_**2+yy_**2<=22**2
def stray(M):                                            # 太さ44より細く、輪郭の外へ出ている毛: [(長さ, 上向きの角度)], 量, 取りのぞいた形
    M=M.copy(); M[OY+140:]=False; P=np.pad(M,60,mode='edge'); P[OY+200:]=P[OY+199]; D=nd.distance_transform_edt(P); core=D>22; op=nd.distance_transform_edt(~core)<=22
    op,M=op[60:-60,60:-60],M; rest=M&~op; rest[OY+128:]=False; lab,n=nd.label(rest,np.ones((3,3))); dist=nd.distance_transform_edt(~op); out=[]; keep=np.zeros_like(M)
    for i,sl in enumerate(nd.find_objects(lab),1):
        r=lab[sl]==i; L=dist[sl][r].max()
        if L<26: continue                                 # 目からアゴまでの1割より短いものは数えない
        ys,xs=np.nonzero(r); ds=dist[sl][r]; k=ds.argmax(); o=ds<ds.min()+6; by,bx=ys[o].mean(),xs[o].mean(); m=(ds>L*.55)&(ds<L*.75); m=m if m.any() else o
        out.append((float(L),float(np.degrees(np.arctan2(ys[m].mean()-ys[k],abs(xs[k]-xs[m].mean())))))); keep[sl]|=r
    return out,keep.sum()/max(op.sum(),1)*100,keep
def chin(F):                                             # アゴ先の角度(アゴ先から、目までの高さの5〜25%の所の両側の線)と、先の丸み(5%の所の幅)
    ys=np.nonzero(F.any(1))[0]; b=ys.max(); r=np.arange(int(b-.25*E0),int(b-.05*E0)+1); l=np.array([np.nonzero(F[y])[0][0] for y in r]); R=np.array([np.nonzero(F[y])[0][-1] for y in r])
    a=lambda e,s:np.degrees(np.arctan(s*np.polyfit(b-r,e,1)[0])); return a(l,-1)+a(R,1),(R[-1]-l[-1])/E0*100
def nose(ms):                                            # 横顔の鼻: 目の間と口を結ぶ線からの鼻先の出(%)、鼻先の高さ
    Y=np.arange(90,-231,-2.); z=np.full(len(Y),-np.inf)
    for t in ms[0][ms[1]]:
        if np.abs(t[:,0]).min()>25: continue
        for a,b in ((0,1),(1,2),(2,0)):
            if t[a,1]==t[b,1]: continue
            k=(Y-t[a,1])/(t[b,1]-t[a,1]); z=np.maximum(z,np.where((k>=0)&(k<=1),t[a,2]+k*(t[b,2]-t[a,2]),-np.inf))
    i=np.nonzero((Y<=40)&(Y>=-45))[0]; e=i[z[i].argmin()]; i=np.nonzero((Y<Y[e])&(Y>-118))[0]; n=i[z[i].argmax()]; H=E0+Y[n]; i=np.nonzero((Y<Y[n]-.25*H)&(Y>Y[n]-.55*H))[0]; l=i[z[i].argmax()]
    return (z[n]-z[e]-(z[l]-z[e])*(Y[n]-Y[e])/(Y[l]-Y[e]))/E0*100,Y[n]
def one(a):
    n,ms,y=a
    return y,stray(mask([ms['hair'],ms['head']],y))[:2],chin(mask([ms['face']],y)) if abs((y+180)%360-180)<=45 else None
def run(n,ms,pool):
    V=pool.map(one,[(n,ms,y) for y in range(0,360,15)]); c=[len(v[1][0]) for v in V]; up=[sum(t[1]>-10 for t in v[1][0]) for v in V]; A=[v[1][1] for v in V]; C={v[0]:v[2] for v in V if v[2]}
    print(f"{n:12s} 毛 {np.mean(c):4.1f}本(多い向き{max(c)}) 上か横 {np.mean(up):4.1f}本 量 {np.mean(A):4.1f}% | アゴ先 "+' '.join(f"{y if y<180 else y-360}度:{C[y][0]:.0f}°/{C[y][1]:.0f}" for y in (0,15,30,45))+' | 鼻 出{:.1f}% 高さ{:.0f}'.format(*nose(ms['face'])),flush=True)
if __name__=='__main__':
    a=sys.argv[1:]; dr=a[a.index('--draw')+1] if '--draw' in a else None; a=[x for x in a if x not in ('--draw',dr)]
    with Pool(4) as pool:
        for x in a: run(os.path.basename(x).replace('.vrm','') if x.endswith('.vrm') else '主人公',vrm(x) if x.endswith('.vrm') else ours(x),pool)
