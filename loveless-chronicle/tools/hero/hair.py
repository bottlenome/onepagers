# 髪型どうしで共通の道具: 地の髪、頭をおおう面、束の置き方、結びひも。髪型は hair_名.py(build.py から呼ぶ)
# 点は、正面 f・斜め q・横 s・後ろ b の絵の上の (x, y, 面からの浮き)。4つめがあれば奥行き z
def cap(hl,deep=-22,jag=46,naz=120,nel=40):      # 地の髪(いつも暗い): 生えぎわ hl より上だけ
    az=np.arange(naz)*360/naz; aa=np.tile(az,nel); HJ=np.where(np.arange(naz)%2==0,1.,-1.)*(1.5+3*np.abs(np.sin(np.arange(naz)*2.3)))*(np.minimum(az,360-az)<jag); jj=np.repeat(np.arange(nel)/(nel-1),naz); hh=hl(np.abs((aa+180)%360-180))+np.tile(HJ,nel); j2=1-(1-jj)**1.8; shell(aa,hh+(376-hh)*j2,hh,deep,1.)
def capP(a,y,up,deep=-16):
    d0=np.stack([np.sin(np.radians(a)),0*a,np.cos(np.radians(a))],-1); lo,hi=np.full(len(a),-1.5),np.full(len(a),3.); k=np.clip(up/95,0,1); k=k*k*(3-2*k)
    for _ in range(26):
        m=(lo+hi)/2; d=unit(d0+np.outer(m,A(0,1,0))); R1=Rt(SKULL,d)+5; R2=Rt(SHELL,d)+deep; r=R1*(1-k)+np.maximum(R2,R1)*k; b=(O+d*r[:,None])[:,1]<y; lo=np.where(b,m,lo); hi=np.where(b,hi,m)
    return O+d*r[:,None]
def dome(p,f0,occ,naz=120,nel=40,ol=1.):
    f=grid(naz,nel,True); L0=(nel-1)*naz; f=np.concatenate([f,[[L0+i,L0+(i+1)%naz,L0+naz] for i in range(naz)]]); n=vnorm(p,f)
    if n[L0+3]@A(0,1,0)<0: f=f[:,::-1]; n=-n
    hair.add(p,n,np.zeros((len(p),2)),np.concatenate([np.tile([occ,ol,0,0.],(len(p),1)),snorm(p)],-1),f,nu=naz)
def shell(aa,rows_y,hh,deep,occ):
    p=capP(aa,rows_y,rows_y-hh,deep); dome(np.vstack([p,[O+A(0,Rt(SHELL,A(0,1,0)[None])[0]+deep,0)]]),0,occ)
def top(ml,lift=0.,naz=120,nel=40,hug=0.):       # 頭の上から後ろをおおう明るい面: 高さ ml(前からの角度) まで。hug: へりから この高さまでは、地の頭にそわせる(引っぱって結ぶ髪)
    aa=np.tile(np.arange(naz)*360/naz,nel); jj=np.repeat(np.arange(nel)/(nel-1),naz); y0=ml(np.abs((aa+180)%360-180)); tp=Rt(SHELL,A(0,1,0)[None])[0]; y2=y0+(60+tp-.3-y0)*(1-(1-jj)**2.4); d0=np.stack([np.sin(np.radians(aa)),0*aa,np.cos(np.radians(aa))],-1); lo,hi=np.full(len(aa),-1.5),np.full(len(aa),6.); K_=np.clip((y2-y0)/max(hug,1),0,1); K_=K_*K_*(3-2*K_); K_=np.maximum(K_,np.clip((66-np.abs((aa+180)%360-180))/20,0,1))
    for _ in range(28): m=(lo+hi)/2; d=unit(d0+np.outer(m,A(0,1,0))); r=Rt(SHELL,d)+lift-4*np.clip(1-jj*6,0,1); r=r if not hug else np.minimum(r,(Rt(SKULL,d)+7)*(1-K_)+r*K_); b=(O+d*r[:,None])[:,1]<y2; lo=np.where(b,m,lo); hi=np.where(b,hi,m)
    dome(np.vstack([O+d*r[:,None],[O+A(0,tp+lift,0)]]),0,0.)
def HZ(v,q):
    if len(q)<4: return H(v,q[0],q[1],q[2])
    o,d=ray(v,q[0],q[1]); return o+d*(q[3]-o[2])/d[2]
def SX(p,l,d): q=p+A(d,0,0); return put(q[None],float(l))[0] if d and l<9 else q
MX=lambda p:p*A(-1,1,1)
def LK(v,P,w,dx=0,**k): return lock([SX(HZ(v,q),q[2],(dx[i] if isinstance(dx,list) else dx*min(1,i/2))) for i,q in enumerate(P)],w,**k)
def LM(v,P,w,**k): return lock([MX(HZ(v,q)) for q in P],w,**k)          # 体の右側に同じ束
def L2(v,P,w,**k): LK(v,P,w,**k); LM(v,P,w,**k)
def SK(v,P,w): strokes(ink,np.array([H(v,x,y,3) for x,y in P]),w,snorm,lift=0.,push=22.)      # 墨の線
def SKM(v,P,w): strokes(ink,np.array([MX(H(v,x,y,3)) for x,y in P]),w,snorm,lift=0.,push=22.)
Sd=lambda x,y,X:A(X,(485-y)*1.111,(430-x)*1.111)          # 横の絵の点と、左右の位置 X
def tie(c,t_,R=((-15,18),(-12,26),(4,28),(20,26),(23,18))):       # 結びひも: 中心 c, 向き t_, (向きにそった位置, 太さ)
    t_=unit(t_); u_=unit(np.cross(t_,A(1,0,0))); v_=np.cross(t_,u_); a_=np.linspace(0,2*np.pi,24,endpoint=False); p=np.stack([c+t_*h+np.outer(np.cos(a_),u_)*r+np.outer(np.sin(a_),v_)*r for h,r in R]).reshape(-1,3); f=grid(24,len(R),True); n=vnorm(p,f)
    if (n[50]@(p[50]-c-t_*R[2][0]))<0: f=f[:,::-1]; n=-n
    hair.add(p,n,np.zeros((len(p),2)),np.concatenate([np.tile([0,1,-1,0.],(len(p),1)),n],-1),f,nu=24,steps=((2,1),(4,2)))
def AY(a,y,l=0.):                                  # 前からの角度 a(度) と高さ y で決めた、面の上(+l)の点
    a=np.radians(a); R=150.
    for _ in range(14): q=put(A(np.sin(a)*R,y,np.cos(a)*R)[None],0.)[0]; R=max(np.hypot(q[0],q[2])*(1. if abs(q[1]-y)<1 else np.clip((q[1]-60)/(y-60) if abs(y-60)>30 else 1.,.5,2.)**-.5),4.)
    return put(A(np.sin(a)*R,y,np.cos(a)*R)[None],float(l))[0]
def OV(s,t,l=0.): t=np.radians(t); c=np.sqrt(1-s*s); return put(O+100*A(s,np.sin(t)*c,np.cos(t)*c)[None],float(l))[0]          # 左右の位置 s(-1..1)と、額から頭ごしに後ろへ回る角 t
