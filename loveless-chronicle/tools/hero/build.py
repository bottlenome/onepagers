# 主人公の頭の形を作る: python build.py 出力先
import json, os, sys; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); OUT=sys.argv[1]; os.makedirs(OUT,exist_ok=True)
from geo import *; HAIR=os.environ.get('HAIR','tied')
H=lambda v,x,y,l=0.:hit(v,x,y,l)
skin,hair,ink,inkF=Mesh(),Mesh(),Mesh(),Mesh()
_sa=skin.add
def sadd(p,n,uv,x,f,on=None,**k): _sa(p,n,uv,np.concatenate([x,unit(np.asarray(n if on is None else on,float))],-1),f,**k)
skin.add=sadd
uvf=lambda p:np.stack([(p[:,0]+170)/340,(p[:,1]+240)/490],-1)
PLAIN=A(.5,.97)
# ---- 顔 ----  aux: (かげ 0..1, 線の太さ, 種類, 0)
ys=np.unique(np.r_[np.linspace(-231,-205,9),np.linspace(-205,-60,40),np.linspace(-60,60,26),np.linspace(60,250,20)]); tt=np.linspace(-1,1,81); tt=90*np.sign(tt)*np.abs(tt)**1.15
F=np.stack([faceP(tt,y) for y in ys]); nv,nu=F.shape[:2]; p=F.reshape(-1,3); f=grid(nu,nv); n=vnorm(np.stack([faceP(tt,y,0.) for y in ys]).reshape(-1,3),f)
on=n.reshape(nv,nu,3).copy(); on[:,0]=A(-1,0,0)+A(0,1,0)*np.clip((-60-ys)/260,-.0,.8)[:,None]*-1; on[:,-1]=on[:,0]*A(-1,1,1); on[0]+=A(0,-2.5,0); on=on.reshape(-1,3)
sph=unit(p*A(1.15,.55,1.)-A(0,-10,-40)); skin.add(p,unit(n*.45+sph*.55),uvf(p),np.stack([0*p[:,0],1+.35*np.clip((-60-p[:,1])/60,0,1),0*p[:,0],0*p[:,0]],-1),f,on,nu=nu,close=False)
q=np.concatenate([F[0],F[0]*A(.9,1,1)+A(0,5,-16)]); f=grid(nu,2); skin.add(q,np.tile(A(0,-1,0),(2*nu,1)),np.tile(PLAIN,(2*nu,1)),np.tile([1,1.3,1,0.],(2*nu,1)),f[:,::-1],np.concatenate([on[:nu],on[:nu]]),nu=nu,close=False,steps=((2,1),(4,1)))
# 横と、あごの下
c=lambda y,a:A(0,0,0)
def neck(a,y): k=(-y-211)/83; zc=8-8*k; f=1+.34*np.clip((-262-y)/85,0,1)**1.6; bk=np.clip(-np.cos(a),0,1); return np.stack([88*f*np.sin(a),y*np.ones_like(a),zc+98*(1+(f-1)*.4)*np.cos(a)-bk*np.clip((-120-y)/120,0,1)*16],-1)
for s in (-1,1):
    E=F[:,-1 if s>0 else 0]; i=ys>=-84; e=E[i]; rows=[]
    for k in np.linspace(0,1,8): q=e.copy(); q[:,2]=e[:,2]*(1-k)-62*k; g=np.clip((-e[:,1]+5)/80,0,1)**1.3; q[:,0]=e[:,0]*(1-(.10+.55*g)*k**1.3); rows.append(q)
    q=np.stack(rows,1); p=q.reshape(-1,3); f=grid(8,len(e)); f=f if s>0 else f[:,::-1]; n=vnorm(p,f); skin.add(p,unit(n*.45+unit(p*A(1.15,.55,1.)+A(0,10,40))*.55),np.tile(PLAIN,(len(p),1)),np.tile([0,1,0,0.],(len(p),1)),f,np.repeat((on.reshape(nv,nu,3)[:,-1 if s>0 else 0])[i],8,0)*np.linspace(1,.2,8)[np.tile(np.arange(8),len(e))][:,None],nu=8,close=False)
    e=E[ys<=-82][::-1]; a=np.arctan2(e[:,0],e[:,2]-5); d=np.hypot(e[:,0]-88*np.sin(a),e[:,2]-5-98*np.cos(a)); t=neck(a,e[:,1]+.16*d+4); q=np.stack([e*(1-k)+t*k for k in np.linspace(0,1,5)],1); p=q.reshape(-1,3); f=grid(5,len(e)); f=f[:,::-1] if s>0 else f; n=vnorm(p,f); oe=(on.reshape(nv,nu,3)[:,-1 if s>0 else 0])[ys<=-82][::-1]; skin.add(p,n,np.tile(PLAIN,(len(p),1)),np.tile([1,1.15,1,0.],(len(p),1)),f,np.repeat(oe,5,0),nu=5,close=False)
a=np.radians(np.arange(0,360,7.5)); yn=np.linspace(-10,-350,22); q=np.stack([neck(a,y) for y in yn]); p=q.reshape(-1,3); f=grid(len(a),len(yn),True)[:,::-1]; skin.add(p,vnorm(p,f),np.tile(PLAIN,(len(p),1)),np.tile([0,1,2,0.],(len(p),1)),f,nu=len(a))
# ---- 耳 ----
def strokes(mesh,pts,w,nrm,n=24,lift=1.,push=2.):
    p=CubicSpline(np.r_[0,np.cumsum(np.linalg.norm(np.diff(pts,axis=0),axis=1))],pts)(np.linspace(0,np.linalg.norm(np.diff(pts,axis=0),axis=1).sum(),n)); t=np.linspace(0,1,n); ww=crv(list(zip(np.linspace(0,1,len(w)),w)))(t)[:,None]/2; T=unit(np.gradient(p,axis=0)); N=nrm(p) if callable(nrm) else np.broadcast_to(nrm,p.shape); S=unit(np.cross(T,N)); q=np.stack([p-S*ww+N*lift,p+S*ww+N*lift],1).reshape(-1,3); mesh.add(q,np.repeat(N,2,0),np.zeros((2*n,2)),np.tile([push,0,0,0.],(2*n,1)),grid(2,n),nu=2,close=False,steps=((1,3),(1,8)))
e2=lambda x,y:((430-x)*1.111,(485-y)*1.111)
ear=np.array([e2(*q) for q in [(437,478),(446,460),(462,453),(478,461),(490,483),(495,508),(489,533),(472,553),(456,566),(438,568),(430,552),(428,520),(430,496)]]); ear=CubicSpline(np.arange(len(ear)+1),np.vstack([ear,ear[:1]]),bc_type='periodic')(np.linspace(0,len(ear),56,endpoint=False))
ec=ear.mean(0); ex=lambda z:151+np.clip(8-z,0,90)*.42
for s in (-1,1):
    R=[]; 
    for k,h in ((1.,-16),(1.03,-4),(1.,5),(.9,6),(.8,1),(.5,-3),(.05,-3)): q=ec+(ear-ec)*k; R.append(np.stack([s*(ex(q[:,0])+h),q[:,1],q[:,0]],-1))
    p=np.stack(R).reshape(-1,3); f=grid(56,7,True); f=f if s<0 else f[:,::-1]; n=vnorm(p,f)
    if (n[56*2]@A(s,0,0))<0: f=f[:,::-1]; n=-n
    skin.add(p,n,np.tile(PLAIN,(len(p),1)),np.tile([.0,1,3,0.],(len(p),1)),f,nu=56,steps=((2,1),(4,2))); nn=unit(A(s,0,-.42*1))
    for c in ([(441,488),(452,466),(468,465),(482,482),(486,505),(478,526),(462,542),(446,545)],[(433,488),(444,496),(462,500),(465,514),(456,528),(444,534)],[(440,500),(442,514),(434,524)]):
        z=np.array([e2(*q) for q in c]); strokes(inkF,np.stack([s*(ex(z[:,0])+5),z[:,1],z[:,0]],-1),[0,2.4,2.4,2,0],nn)
for s in (-1,1): strokes(inkF,np.array([[s*135,-88,22],[s*134.5,-104,38],[s*127.5,-120,49],[s*120.5,-131,56]]),[2.6,2.4,1.6,0],unit(A(s,-.15,.2)),push=6.)
# ---- 髪 ----  aux: (かげ, 線の太さ, 房の番号, 根もと→先)
ids=[0]; RNG=np.random.default_rng(5)
def lock(pts,w,th=.30,occ=0.,seg=20,m=8,free=None,ol=1.,root=14.,tag=0):
    pts=np.array(pts,float); t=np.r_[0,np.cumsum(np.linalg.norm(np.diff(pts,axis=0),axis=1))]; t/=t[-1]; u=np.linspace(0,1,seg)**.92; C=CubicSpline(t,pts)(u); ww=np.maximum(crv(list(zip(t,w)))(u),.15); T=unit(np.gradient(C,axis=0))
    l=lev(C);
    if free is None and root>0: C=put(C,l-root*np.clip(1-u/.2,0,1)**2); l=lev(C); T=unit(np.gradient(C,axis=0))
    N=snorm(C) if free is None else unit(C-free(C)); N=unit(N-T*(N*T).sum(1)[:,None])
    for i in range(1,seg):
        g=np.clip((l[i]-8)/22,0,1)
        if g>0: o=N[i-1]-T[i]*(N[i-1]@T[i]); N[i]=unit(N[i]*(1-g)+unit(o)*g)
    S=unit(np.cross(T,N)); a=np.linspace(0,2*np.pi,m,endpoint=False); cs,sn=np.cos(a),np.sin(a); up=np.where(sn>0,np.abs(sn),sn*.45); th_=th+(.85-th)*np.clip((l-10)/25,0,1)*(free is None); olw=ol*(1-.55*np.clip((u-.6)/.4,0,1))
    R=[]
    for i in range(seg):
        q=C[i]+S[i]*(cs*ww[i])[:,None]; h=up*th_[i]*ww[i]; k=0. if free is not None else float(np.clip((60-l[i])/40,0,1)); a1=q+N[i]*h[:,None]; R.append(a1 if k==0 else a1*(1-k)+put(q,l[i]+h)*k)
    p=np.stack(R).reshape(-1,3); f=grid(m,seg,True); n=vnorm(p,f)
    if (n.reshape(seg,m,3)[seg//3,m//4]@N[seg//3])<0: f=f[:,::-1]; n=-n
    f=np.concatenate([f,[[0,j,j+1] if 1 else 0 for j in range(1,m-1)]]); ids[0]+=1; sn_=snorm(p) if free is None else unit(p-free(p))
    k=np.clip((lev(p)-20)/80,0,1)[:,None]; sn_=unit(sn_*(1-k)+np.repeat(N,m,0)*k) if free is None else sn_
    aux=np.stack([np.broadcast_to(np.asarray(occ,float),(seg,)).repeat(m) if np.ndim(occ)==0 else crv(list(zip(np.linspace(0,1,len(occ)),occ)))(u).repeat(m),olw.repeat(m),np.full(seg*m,(tag or ids[0])*1.),u.repeat(m)],-1); sd=-np.sign(S[seg//2]@A(.50,.45,.74)) or 1.; hair.add(p,n,np.stack([np.tile(cs,seg),np.tile(cs*sd,seg)],-1),np.concatenate([aux,sn_],-1),f,nu=m)   # uv: 束の中の左右(-1..1)、光の反対がわほど大きい左右
    return p
HEAD={}
for f_ in ('hair.py','hair_'+HAIR+'.py'): exec(open(os.path.join(HERE,f_)).read())
# ---- 書き出し ----
import expr, pack
if 'FACE' in os.environ: pack.face(os.path.join(OUT,'tface_'+NAME+'.bin'),skin,inkF,expr)
if 'HAIR' in os.environ: pack.hair(os.path.join(OUT,'thair_'+HAIR+'.bin'),hair,ink,skin,**HEAD)
if 'PLAIN' in os.environ:          # measure.py で測る用に、そのままの形も書く
    out={}; buf=b''
    for k,m in dict(skin=skin,hair=hair).items():
        P_,N_,U_,X_,F_=m.get(); P_=morph(P_) if k=='skin' else P_; d=dict(c=len(P_))
        for nm,a in (('p',P_.astype('<f4')),('n',N_.astype('<f4')),('u',U_.astype('<f4')),('x',X_.astype('<f4')),('f',F_.astype('<u4'))): d[nm]=[len(buf),a.size,a.shape[1]]; buf+=a.tobytes()
        out[k]=d
    open(os.path.join(OUT,'m.bin'),'wb').write(buf); json.dump(out,open(os.path.join(OUT,'m.json'),'w'))
