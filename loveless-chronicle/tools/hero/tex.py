# 顔の絵(目・まゆ・鼻・口)。単位は geo.py と同じ。1単位 = K px で描いて半分に縮める
import numpy as np, sys
from PIL import Image, ImageDraw, ImageFilter
from scipy.interpolate import CubicSpline
from geo import crv
X0,X1,Y0,Y1=-170,170,-240,250; K=12
SKIN=(249,224,205); INK=(42,26,28)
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
def eye(C,sd):
    M=lambda p:[(x*sd,y) for x,y in p]
    top=sp([(45,-6),(54,4),(68,11),(88,14.5),(108,15),(127,12),(138,6),(144,0)]); low=sp([(144,0),(139,-11),(128,-19.5),(108,-23.5),(86,-22.5),(66,-19),(50,-12),(45,-6)])
    op=C.mask(M(np.vstack([top,low])))
    C.poly(M(np.vstack([top,low])),(244,244,248)); C.poly(M(np.vstack([top,(top-[0,9])[::-1]])),(190,192,212),op)
    # ひとみ
    cx,cy=93*sd,-1.5; C.poly(ell(cx,cy,24.5,25.5),INK,op); im=ell(cx,cy,21.5,22.5); m=np.minimum(np.asarray(C.mask(im)),np.asarray(op)); yy=np.linspace(Y1,Y0,C.im.size[1])[:,None]; t=np.clip((cy+8-yy)/27,0,1); t=t*t*(3-2*t)
    col=np.array([40,16,15.])*(1-t[...,None])+np.array([226,120,50.])*t[...,None]; L=Image.fromarray(np.broadcast_to(col,(C.im.size[1],C.im.size[0],3)).astype('uint8')); C.im.paste(L,(0,0),Image.fromarray(m))
    C.poly(ell(cx,cy-14,12.5,5.5),(246,164,88),op); C.poly(ell(cx,cy+3,11.5,14),(30,12,12),op)
    C.poly(sp([(cx-17,cy+12),(cx-5,cy+13.5),(cx+2,cy+9),(cx-3,cy+2.5),(cx-12,cy+1),(cx-17,cy+5)],60,True),(255,255,255),op); C.poly(ell(cx+11,cy-9,3.2,4),(255,236,214),op)
    # まつ毛
    up=sp([(38,-8),(49,8),(65,19.5),(88,25.5),(110,26.5),(128,23),(141,14.5),(149,6)]); dn=sp([(148,6),(144,-2),(140,2),(134,6.5),(126,9.5),(108,12),(88,11.5),(68,7.5),(54,1.5),(40,-8)],90)
    C.poly(M(np.vstack([up,dn])),INK); C.line(M([(148,5),(145,-3),(141,-10)]),[3,5,0],INK); C.line(M([(35,-1),(45,8),(57,15)]),[0,2.2,2.2],INK)
    C.line(M([(58,-17.5),(74,-21.5),(92,-24),(112,-25),(128,-22.5),(140,-15)]),[0,1.4,2,2.8,2.8,0],INK); C.line(M([(112,-25),(124,-27.5),(130,-28)]),[0,1.4,0],INK)
    C.line(M([(40,21),(56,29.5),(80,34.5),(106,35.5),(128,32),(147,24)]),[0,1.8,2.2,2.2,1.8,0],(176,118,98))
def brow(C,sd):
    p=sp([(x*sd,y) for x,y in [(36,33),(52,41),(75,48),(102,53),(128,55),(149,52)]],80); C.line(p[::8],[1,8.5,9.5,8.5,6.5,4.6,3,1.8,.8],(58,38,36))
def face(path):
    C=Cv()
    for s in (-1,1):
        C.poly([(x*s,y) for x,y in sp([(27,36),(40,40),(52,38),(46,26),(38,14),(28,20)],60,True)],(240,203,180)); eye(C,s); brow(C,s)
    C.poly(sp([(1,-74),(-7,-86),(-10.5,-96),(-5,-102),(1,-108),(1.5,-92)],60,True),(219,163,138)); C.line([(1.5,-88),(.5,-98),(2,-108)],[0,2.6,1.2],INK)
    C.line([(-41,-132),(-37,-135),(-20,-136),(0,-136.8),(20,-137),(39,-135.6),(44,-132)],[2.5,3.4,2,1.6,2,3.4,2.5],INK)
    M=Cv(); M.im=Image.new('RGB',M.im.size,(0,0,0)); [brow(M,s) for s in (-1,1)]; M.im.convert('L').point(lambda v:255 if v>20 else 0).resize((M.im.width//4,M.im.height//4),Image.LANCZOS).save(path.replace('face.png','brow.png'))
    C.im=C.im.resize((C.im.width//2,C.im.height//2),Image.LANCZOS); C.im.save(path); return C.im
