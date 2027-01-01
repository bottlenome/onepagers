# 顔の絵(目・まゆ・鼻・口)。単位は geo.py と同じ。1単位 = K px で描いて半分に縮める
import numpy as np, sys
from PIL import Image, ImageDraw, ImageFilter
from scipy.interpolate import CubicSpline
from geo import crv
X0,X1,Y0,Y1=-170,170,-240,250; K=12
SKIN=(249,224,205); INK=(42,26,28); LASH=(3,0,0)   # まつ毛とひとみのふちは、ゲームの絵づくりで明るくなるぶん、黒に近くしておく
def sp(pts,n=60,closed=False):
    p=np.array(pts,float)
    if closed: p=np.vstack([p,p[:1]])
    t=np.r_[0,np.cumsum(np.sqrt(np.hypot(*(p[1:]-p[:-1]).T)))]; return CubicSpline(t,p,bc_type='periodic' if closed else 'natural')(np.linspace(0,t[-1],n))
class Cv:
    def __init__(s): s.im=Image.new('RGB',((X1-X0)*K,(Y1-Y0)*K),SKIN)
    def q(s,p): return [((x-X0)*K,(Y1-y)*K) for x,y in p]
    def mask(s,p): m=Image.new('L',s.im.size,0); ImageDraw.Draw(m).polygon(s.q(p),fill=255); return m
    def poly(s,p,c,clip=None,a=1.):
        m=s.mask(p)
        if clip is not None: m=Image.fromarray(np.minimum(np.asarray(m),np.asarray(clip)))
        if a<1: m=m.point(lambda v:int(v*a))
        s.im.paste(tuple(c),(0,0),m)
    def line(s,pts,w,c,clip=None,n=90):    # 太さの変わる線。w は点ごとの太さ
        p=sp(pts,n); t=np.linspace(0,1,n); w=crv(list(zip(np.linspace(0,1,len(w)),w)))(t)/2; d=np.gradient(p,axis=0); d/=np.hypot(*d.T)[:,None]; m=np.stack([-d[:,1],d[:,0]],-1)*w[:,None]; s.poly(np.vstack([p+m,(p-m)[::-1]]),c,clip)
def ell(cx,cy,rx,ry,r=0,n=80): t=np.linspace(0,2*np.pi,n,endpoint=False); a=np.radians(r); x,y=rx*np.cos(t),ry*np.sin(t); return np.stack([cx+x*np.cos(a)-y*np.sin(a),cy+x*np.sin(a)+y*np.cos(a)],-1)
def eye(C,sd):       # 幅と高さは正面の絵に合わせる。目頭はとがらせず、線も引かないで開けておく(とがらせると切れ長になる)
    M=lambda p:[(x*sd,y) for x,y in p]
    top=sp([(50,3),(54,10.5),(66,15.5),(86,18),(104,18),(119,14.5),(128,8),(132,1)]); low=sp([(132,1),(129,-8),(119,-16),(102,-20),(84,-20.5),(66,-19),(54,-14),(49.5,-6),(50,3)])
    op=C.mask(M(np.vstack([top,low])))
    C.poly(M(np.vstack([top,low])),(246,246,249)); C.poly(M(np.vstack([top,(top-[0,8])[::-1]])),(192,194,214),op)
    # ひとみ
    cx,cy=88*sd,0.; C.poly(ell(cx,cy,29,26.5),LASH,op); im=ell(cx,cy,25.5,23.5); m=np.minimum(np.asarray(C.mask(im)),np.asarray(op)); yy=np.linspace(Y1,Y0,C.im.size[1])[:,None]; t=np.clip((cy+6-yy)/23,0,1); t=t*t*(3-2*t)
    col=np.array([16,5,5.])*(1-t[...,None])+np.array([230,124,52.])*t[...,None]; L=Image.fromarray(np.broadcast_to(col,(C.im.size[1],C.im.size[0],3)).astype('uint8')); C.im.paste(L,(0,0),Image.fromarray(m))
    C.poly(ell(cx,cy-14,15.5,6),(248,170,92),op); C.poly(ell(cx,cy+3,13,14.5),(8,2,2),op)
    C.poly(sp([(cx-24,cy+13),(cx-10,cy+16),(cx+1,cy+12),(cx-3,cy+4.5),(cx-14,cy+1),(cx-24,cy+4)],60,True),(255,255,255),op); C.poly(sp([(cx+10,cy+14),(cx+19,cy+11),(cx+16,cy+4),(cx+11.5,cy+6)],40,True),(255,250,246),op); C.poly(ell(cx+13,cy-11,3.2,3.8),(255,236,214),op)
    # まつ毛
    up=sp([(42,8),(51,16),(65,23),(86,27.5),(106,28.5),(122,25),(134,16.5),(142,5)]); dn=sp([(141,4),(136.5,-3),(132.5,2),(127.5,9),(118,14.5),(104,17.6),(86,17.6),(67,14.5),(55,10.5),(43,7)],90)
    C.poly(M(np.vstack([up,dn])),LASH); C.line(M([(141,4),(137,-4),(131,-12)]),[3,4.5,0],LASH); C.line(M([(38,3),(46,12),(58,19)]),[0,2,2],LASH)
    C.line(M([(60,-19.5),(74,-21.5),(92,-22.5),(108,-22),(121,-18.5)]),[0,2,2.8,2.8,0],LASH); C.line(M([(108,-22),(119,-24),(125,-24)]),[0,1.4,0],LASH)
    C.line(M([(43,25),(59,33),(82,37.5),(106,38),(124,34),(139,27)]),[0,1.8,2.2,2.2,1.8,0],(176,118,98))
def brow(C,sd):
    p=sp([(x*sd,y) for x,y in [(25,37),(43,42.5),(69,47.5),(98,51),(126,53),(149,51.5)]],80); C.line(p[::8],[.8,5,7.4,7.6,6.4,4.8,3.2,2,.8],(58,38,36))
def face(path):
    C=Cv()
    for s in (-1,1):
        C.poly([(x*s,y) for x,y in sp([(27,36),(40,40),(52,38),(46,26),(38,14),(28,20)],60,True)],(240,203,180)); eye(C,s); brow(C,s)
    C.poly(sp([(1,-74),(-7,-86),(-10.5,-96),(-5,-102),(1,-108),(1.5,-92)],60,True),(219,163,138)); C.line([(1.5,-88),(.5,-98),(2,-108)],[0,2.6,1.2],INK)
    C.line([(-41,-132),(-37,-135),(-20,-136),(0,-136.8),(20,-137),(39,-135.6),(44,-132)],[2.5,3.4,2,1.6,2,3.4,2.5],INK)
    M=Cv(); M.im=Image.new('RGB',M.im.size,(0,0,0)); [brow(M,s) for s in (-1,1)]; M.im.convert('L').point(lambda v:255 if v>20 else 0).resize((M.im.width//4,M.im.height//4),Image.LANCZOS).save(path.replace('face.png','brow.png'))
    C.im=C.im.resize((C.im.width//2,C.im.height//2),Image.LANCZOS); C.im.save(path); return C.im
