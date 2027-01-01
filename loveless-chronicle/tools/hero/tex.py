# 顔の絵のうち、表情で動かないもの(鼻、まぶたの上の陰)。目・まゆ・口は expr.py。単位は geo.py と同じ。1単位 = K px で描いて半分に縮める
import numpy as np, sys
from PIL import Image, ImageDraw, ImageFilter
from scipy.interpolate import CubicSpline
from geo import crv
X0,X1,Y0,Y1=-170,170,-240,250; K=8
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
def face(path):
    C=Cv()
    for s in (-1,1):
        C.poly([(x*s,y) for x,y in sp([(28,31),(42,38),(62,41),(54,32),(43,22),(35,9),(30,19)],60,True)],(240,203,180))
    C.poly(sp([(1,-74),(-7,-86),(-10.5,-96),(-5,-102),(1,-108),(1.5,-92)],60,True),(219,163,138)); C.line([(1.5,-88),(.5,-98),(2,-108)],[0,2.6,1.2],INK)
    C.im=C.im.resize((C.im.width//2,C.im.height//2),Image.LANCZOS); C.im.save(path); return C.im
