# ゲームで読む形(assets/models/people/tface_*.bin, thair_*.bin)に詰める: 長さ4の数 + 見出し(JSON) + 表。全体を gzip する
import gzip, json, numpy as np
from scipy.ndimage import gaussian_filter
from geo import morph, unit, A, K
Q=40.                                              # 位置は 1/40 単位まで
def box(path,head,arrays):
    buf=b''; at={}
    for k,a in arrays.items(): buf+=b'\0'*(-len(buf)%4); at[k]=[len(buf),a.size,a.dtype.str[1:]]; buf+=a.tobytes()
    h=json.dumps(head|dict(at=at),separators=(',',':')).encode(); h+=b' '*(-len(h)%4); open(path,'wb').write(gzip.compress(np.uint32(len(h)).tobytes()+h+buf,9,mtime=0)); print(path.split('/')[-1],head.get('v'),[a.size//3 for k,a in arrays.items() if k[0]=='i'],len(open(path,'rb').read())//1024,'KB')
i8=lambda v:np.clip(np.round(v*127),-127,127).astype('i1'); pad=lambda a:np.concatenate([a,np.zeros((len(a),4-a.shape[1]),a.dtype)],1)
def mesh(M,I,mv=lambda p:p):                        # I: 墨の線。種類 254。結びひもは 255
    P,N,U,X,_=M.get(); p2,n2,u2,x2,_=I.get(); P=mv(np.concatenate([P,p2])); x=np.zeros((len(P),4)); n=len(N); x[:n,0]=X[:,0]*255; x[:n,1]=X[:,1]*120; x[:n,2]=np.where(X[:,2]<0,255,X[:,2]); x[:n,3]=X[:,3]*255; x[n:,0]=x2[:,0]*8; x[n:,2]=254
    L=[np.concatenate([a,b+n]).astype('u2') for a,b in zip(M.levels(),I.levels())]; L[2]=M.levels()[2].astype('u2'); assert len(P)<65536
    return P,dict(pos=np.round(P*Q).astype('i2'),nrm=pad(i8(np.concatenate([N,n2]))),sn=pad(i8(np.concatenate([X[:,4:7],n2]))),uv=np.round(np.clip(np.concatenate([U,u2]),-1,1)*32767).astype('i2'),aux=np.clip(np.round(x),0,255).astype('u1'),i0=L[0],i1=L[1],i2=L[2])
def face(path,skin,ink,expr):
    P,a=mesh(skin,ink,morph); T=expr.table(); a['x']=np.round(np.clip(T,-400,400)*64).astype('i2'); box(path,dict(v=len(P),q=Q,x=expr.info(),chin=float(P[:len(skin.get()[0]),1][(np.abs(P[:len(skin.get()[0]),0])<5)&(P[:len(skin.get()[0]),2]>150)].min())),a)
# 前髪が顔に落とす影: 頭に付いた光(Lh)から見て、顔より手前に髪がある所。256x256
Lh=unit(A(.20,.30,.93)); RT=unit(np.cross(A(0,1,0),Lh)); UT=np.cross(Lh,RT); S=340; N=512
def zbuf(P,F):
    q=np.stack([(P@RT/S*.5+.5)*N,(P@UT/S*.5+.5)*N],-1); d=P@Lh; Z=np.full((N,N),-1e9)
    for a,b,c in F:
        A_,B_,C_=q[a],q[b],q[c]; x0,x1=int(max(np.floor(min(A_[0],B_[0],C_[0])),0)),int(min(np.ceil(max(A_[0],B_[0],C_[0])),N-1)); y0,y1=int(max(np.floor(min(A_[1],B_[1],C_[1])),0)),int(min(np.ceil(max(A_[1],B_[1],C_[1])),N-1))
        D=(B_[0]-A_[0])*(C_[1]-A_[1])-(C_[0]-A_[0])*(B_[1]-A_[1])
        if x1<x0 or y1<y0 or abs(D)<1e-6: continue
        X,Y=np.meshgrid(np.arange(x0,x1+1)+.5,np.arange(y0,y1+1)+.5); u=((X-A_[0])*(C_[1]-A_[1])-(C_[0]-A_[0])*(Y-A_[1]))/D; v=((B_[0]-A_[0])*(Y-A_[1])-(X-A_[0])*(B_[1]-A_[1]))/D; w=(u>=-.001)&(v>=-.001)&(u+v<=1.001)
        z=d[a]+u*(d[b]-d[a])+v*(d[c]-d[a]); s=Z[y0:y1+1,x0:x1+1]; s[w]=np.maximum(s[w],z[w])
    return Z
def hair(path,M,I,skin,**head):
    P,a=mesh(M,I); hf=M.levels()[1]; H=zbuf(M.get()[0],hf[M.get()[3][hf[:,0],2]!=252]); sp=skin.get()[0]; f=skin.levels()[1]; f=f[(sp[f][:,:,2]>0).all(1)]; Z=zbuf(sp,f); m=((H>Z+3)&(Z>-1e8)).astype(float); m[Z<-1e8]=(H>-1e8)[Z<-1e8]; m=gaussian_filter(m,1.4)[:].reshape(N//2,2,N//2,2).mean((1,3)); a['sh']=np.round(m*255).astype('u1'); box(path,dict(v=len(P),q=Q,s=N//2)|head,a)
