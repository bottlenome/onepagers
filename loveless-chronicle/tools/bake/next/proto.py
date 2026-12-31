# アゴ5種類の試し(faces.TYPES に足す)。長さは目からアゴ先=1
import sys, os; sys.path.insert(0, '/home/user/onepagers/loveless-chronicle/tools/bake')
import faces as F, face as FC
import numpy as np; from face import ss, A, smin
def _neck(s, p):
    a, b = A((0, -.060, -.020)), A((0, -.215, -.036)); ba = b-a; h = np.clip(((p-a) @ ba)/(ba @ ba), 0, 1); v = p-a-h[:, None]*ba; r = s.P['neck']; f = s.P.get('nflare'); q = (1+.10*ss(.5, 1, h)) if f is None else (1+(f-1)*ss(.22, .62, h)); return np.sqrt((v[:, 0]/1.0)**2+(v[:, 2]/.96)**2+v[:, 1]**2) - r*q
FC.Head.neck = _neck
import inspect, textwrap
FC.KS[:] = [float(np.interp(k, [-1, 0, .12, .22, .32, .42, .52, .62, .70, .80, 1.], [-1, 0, .14, .265, .385, .492, .575, .662, .728, .812, 1.])) for k in FC.KS]          # プロの絵は、鼻と口がもっと下にある(目からあごを1として、鼻 .50、口 .67)
_src = textwrap.dedent(inspect.getsource(FC.Head.base)); assert 'sx*np.abs(x)' in _src
exec(_src.replace('sx*np.abs(x)', 'sx*(np.sqrt(x*x+.016**2)-.016) + P.get("jq", 5.2)*np.clip(cz-z-.016, 0, .07)**2').replace('def base', 'def _base'), FC.__dict__); FC.Head.base = FC._base
_rel = FC.Head.relief; CK = dict(a=.0030, b=.0042, c=.0034)
def _relief(s, x, y):          # 斜めから見た輪郭: ほお骨(目のすぐ下)をふくらませ、口の高さのほほを少しけずり、あご先のわきの角を丸く落とす
    d = _rel(s, x, y); ax = np.abs(x); k = (s.P['ey']-y)/s.P['U']; g = FC.g1; c = s.P.get('ck2', CK)
    return d + c['a']*g(ax, .050, .015)*g(k, .24, .16) - .0026*g(ax, .057, .012)*g(k, -.16, .15) - c['b']*g(ax, .045, .017)*g(k, .68, .17) - c['c']*ss(.002, .020, ax)*g(k, 1.06, .17)
FC.Head.relief = _relief
from faces import eye, sty, brow, SM, BASE, GIRL_EYE, BOY_EYE, STYLE
J = lambda v: list(zip((0,.1,.2,.3,.4,.5,.6,.65,.7,.75,.8,.85,.9,.95,1.), v))
JAW = dict(
    ten =J((.668,.655,.635,.602,.560,.505,.436,.395,.350,.303,.255,.205,.154,.102,.055)),      # 細くとがる
    maru=J((.785,.775,.757,.732,.700,.650,.585,.543,.495,.438,.375,.306,.232,.152,.075)),      # 小さく丸い
    kaku=J((.665,.655,.646,.638,.632,.624,.610,.594,.566,.526,.476,.420,.354,.274,.180)),      # 角ばる
    naga=J((.590,.578,.565,.549,.530,.503,.465,.440,.408,.369,.323,.272,.216,.154,.090)),      # 面長
    futo=J((.640,.643,.651,.661,.668,.670,.660,.648,.628,.598,.557,.503,.432,.335,.215)))      # 太く重い
import json, glob
KK = (0, .2, .4, .5, .6, .7, .8, .9, 1.)
GOAL = dict(ten=(.735,.715,.640,.578,.497,.405,.300,.200,.100), maru=(.830,.812,.745,.688,.610,.515,.405,.280,.130), kaku=(.725,.712,.692,.676,.652,.608,.530,.410,.240), naga=(.665,.650,.602,.563,.512,.452,.374,.280,.150), futo=(.735,.730,.728,.726,.714,.682,.615,.500,.300))
[JAW.update(json.load(open(f))) for f in glob.glob('/tmp/claude-0/s/007426715279/scratchpad/fc/jaw_fit_*.json')]
CR = lambda rx: ((0, .024, -.012), (rx, .0965, .0985))
def head(U, ey, jaw, w0=.0757, ws=.0725, **k):
    d = dict(U=U, wk=JAW[jaw], w=[(.090, .050), (.070, .0640), (.045, ws), (.02, w0)], sag='M', shift=SM); a = k.pop('ala', None); d['ala'] = (a or (.0062, .0032, .0010)); a = d['ala']; d['ala'] = (a[0], ey-.3815*U, a[1], a[2]); d.update(k); return d
mou = lambda **k: dict(BASE['mouth'], **k)
def ec(e, s=1., sy=1., **k): e = {**e, **k}; e['up'] = [(a, b*sy) for a, b in e['up']]; e['lo'] = [(a, b*sy) for a, b in e['lo']]; return e
def br(dy, p, th, dx=0.): return brow([(x+dx, y+dy) for x, y in p], th)
B, G, P_ = F.TYPES['boy'], F.TYPES['girl'], F.TYPES['prince']; BIG, OM = F.TYPES['big'], F.TYPES['oldm']
T = dict(
    jten=dict(head=head(.0965, -.0085, 'ten', .0700, .0680, cran=CR(.0728), nk2=.010, neck=.0350, nflare=1.20, tip=.0950, mouth=mou(w=.0146, up=.0013, lo=.0018, k=.625), jr=.008, ridge=(.0180, .0012), chin=(0., .066, .36, .10)),
              eye=ec(BOY_EYE, c=(.0368, -.0085), w=.0188), st=sty(lash=(1.0, 2.9, 3.6), wing=(1.24, 4.4), spikes=(), lo=(.12, .5), brow=brow([(.0120, .0104), (.0245, .0150), (.0390, .0184), (.0520, .0170), (.0625, .0112)], [1.8, 4.4, 4.7, 2.8, .2])), lip=0.),
    jmaru=dict(head=dict(nin=.0302, neck=.0310, nflare=1.15, nk2=.010, U=.0880, jr=.010, chin=(0., .066, .40, .06), cran=CR(.0752), w=[(.090, .050), (.070, .0625), (.045, .0700), (.02, .0725)], wk=JAW['maru'], mouth=mou(w=.0135, up=.0021, lo=.0024, k=.63)), eye=GIRL_EYE, st=STYLE, lip=.55),
    jkaku=dict(head=head(.1010, -.0060, 'kaku', .0735, .0705, cran=CR(.0765), nin=.0364, neck=.0415, nflare=1.08, nk2=.010, tip=.0965, nk=1.18, nkw=1.25, ala=(.0092, .0046, .0026), mouth=mou(w=.0200, up=.0012, lo=.0017, chin=.0022, k=.625), jr=.007, ridge=(.0165, .0032), cheek=(.040, -.034, .016, .0018), chin=(0., .070, .30, .02)),
               eye=ec(BIG['eye'], c=(.0350, -.0060), w=.0152), st=sty(lash=(.8, 2.0, 2.6), wing=(1.14, 1.0), spikes=(), lo=(.10, .50), brow=brow([(.0105, .0050), (.0220, .0112), (.0365, .0162), (.0480, .0142), (.0590, .0062)], [4.0, 7.6, 8.2, 5.0, .5])), lip=0., wr=.35),
    jnaga=dict(head=head(.1040, -.0050, 'naga', .0690, .0670, cran=CR(.0718), nk2=.010, neck=.0345, nflare=1.20, tip=.0960, nk=1.08, mouth=mou(w=.0152, up=.0014, lo=.0019, k=.625), ridge=(.0190, .0016), jr=.007, cheek=(.040, -.034, .017, .0014), chin=(0., .066, .38, .04)),
               eye=ec(P_['eye'], c=(.0352, -.0050), w=.0178), st=sty(lash=(.9, 2.6, 3.4), wing=(1.28, 4.2), spikes=(), lo=(.12, .55), brow=brow([(.0115, .0134), (.0250, .0180), (.0390, .0212), (.0510, .0194), (.0610, .0132)], [1.4, 3.8, 4.2, 2.4, .2])), lip=.12),
    jfuto=dict(head=head(.1015, -.0055, 'futo', .0745, .0715, nin=.0505, neck=.0540, nk2=.010, tip=.0960, nk=1.22, nkw=1.35, ala=(.0100, .0050, .0030), mouth=mou(w=.0212, up=.0010, lo=.0016, chin=.0026, k=.62), jr=.008, ridge=(.0165, .0036), cheek=(.044, -.040, .018, .0016), chin=(0., .070, .26, .02)),
               eye=ec(BIG['eye'], sy=.92, c=(.0338, -.0055), w=.0142), st=sty(lash=(.7, 1.8, 2.3), wing=(1.12, .6), spikes=(), lo=(.10, .50), brow=brow([(.0095, .0052), (.0215, .0098), (.0360, .0140), (.0480, .0122), (.0585, .0058)], [4.4, 8.2, 8.6, 5.8, .8])), lip=0., wr=.5),
)
def strong(t, lk=1.5, bk=1.6, dy=0., wing=1.):          # 目の上の線を太く、眉を太く低く
    st = dict(t['st']); st['lash'] = tuple(x*lk for x in st['lash']); st['wing'] = (st['wing'][0], st['wing'][1]*wing); b = st['brow']; st['brow'] = dict(pts=[(x, y+dy) for x, y in b['pts']], th=[v*bk for v in b['th']]); st['lo'] = tuple(x*1.35 for x in st['lo']); st['spikes'] = tuple((u, l, n, r*1.35) for u, l, n, r in st['spikes']); return {**t, 'st': st}
T['jten'] = strong(T['jten'], 1.25, .80, -.0030); T['jmaru'] = strong(T['jmaru'], 1.20, 1.25, -.0012); T['jnaga'] = strong(T['jnaga'], 1.20, 1.15, -.0034); T['jkaku'] = strong(T['jkaku'], 1.45, 1.08, -.0008); T['jfuto'] = strong(T['jfuto'], 1.45, 1.10, -.0008)
def lid(t, up=.84, w=.93, sp=1.):          # 上まぶたを下げて、黒目の上を切る。白目をへらす
    e = dict(t['eye']); e['w'] = e['w']*w; e['up'] = [(a, v*up if v > 2.3 else v) for a, v in e['up']]; st = dict(t['st']); st['spikes'] = tuple((u, l*sp, n, r) for u, l, n, r in st['spikes']); d = (1-up)*max(v for _, v in t['eye']['up'])/1000*.7; st['brow'] = dict(pts=[(x*(.97+.03*w), y-d) for x, y in st['brow']['pts']], th=st['brow']['th']); return {**t, 'eye': e, 'st': st}
L_ = F.TYPES['lady']; T['jlady'] = strong(dict(head=head(.0965, -.0075, 'naga', .0690, .0670, cran=CR(.0722), nk2=.010, neck=.0305, nflare=1.18, tip=.0950, mouth=mou(w=.0138, up=.0019, lo=.0024, k=.625), jr=.009, chin=(0., .066, .40, .06)), eye=ec(L_['eye'], c=(.0372, -.0075)), st=L_['st'], lip=.45), 1.10, 1.35, -.0016)
T['jmaru'] = {**T['jmaru'], 'head': {**T['jmaru']['head'], 'U': .0835, 'chin': (0., .064, .40, .012), 'wk': [(k, w*(1+.10*float(ss(.55, .95, np.float64(k))))) for k, w in JAW['maru']], 'jr': .013}}
T['jlady'] = {**T['jlady'], 'head': {**T['jlady']['head'], 'U': .0855, 'chin': (0., .065, .40, .02)}}; T['jten'] = {**T['jten'], 'head': {**T['jten']['head'], 'U': .0878, 'chin': (0., .066, .36, .04)}}
slim = lambda wk, d: [(k, w*(1-d*float(ss(.35, .6, np.float64(k))*(1-ss(.8, 1., np.float64(k)))))) for k, w in wk]
T['jnaga'] = {**T['jnaga'], 'head': {**T['jnaga']['head'], 'U': .0945, 'wk': slim(JAW['naga'], .17)}}
def fit(t, U, slope, cz=None, es=1., mk=None, **hd):          # 目からあごの長さ・あごの線の上がり方・目の大きさ
    h = dict(t['head']); h['U'] = U; c = h['chin']; h['chin'] = (-.0005, .060, slope, .22); h['jr'] = .014; a = h.get('ala') or BASE['ala']; h['ala'] = (a[0], h.get('ey', BASE['ey'])-.460*U, a[2], a[3]); h.update(hd)
    e = dict(t['eye']); e['w'] = e['w']*es*.91; e['ir'] = tuple(v*es*1.05 for v in e['ir']); e['c'] = (e['c'][0]-.0010, e['c'][1]); M = h['mouth'] = dict(h.get('mouth') or BASE['mouth']); M['k'] = .665; h['wk'] = [(k_, v_*(1-.085*float(ss(.50, .72, np.float64(k_))*(1-ss(.93, 1.02, np.float64(k_)))))) for k_, v_ in h['wk']]; M['up'] *= .35; M['lo'] *= .40; M['under'] = M.get('under', BASE['mouth'].get('under', 0))*.4; e['up'] = [(a_, b*es) for a_, b in e['up']]; e['lo'] = [(a_, b*es) for a_, b in e['lo']]; d = (es-1)*.010; st = dict(t['st']); st['brow'] = dict(pts=[(x*(1+(es-1)*.6), y+d) for x, y in st['brow']['pts']], th=st['brow']['th']); return {**t, 'head': h, 'eye': e, 'st': st}
T['jten'] = fit(T['jten'], .0785, .47, es=1.17, jr=.017); T['jnaga'] = fit(T['jnaga'], .0760, .45, es=1.26, jr=.016); T['jlady'] = fit(T['jlady'], .0762, .43, es=1.12, jr=.018); T['jmaru'] = fit(T['jmaru'], .0755, .44, es=1.12, jr=.017)
T['jten'] = lid(T['jten'], .92, .95); T['jmaru'] = lid(T['jmaru'], .93, .94, .55); T['jlady'] = lid(T['jlady'], .93, .97, .6); T['jnaga'] = lid(T['jnaga'], .92, .98)
for k_, d_ in dict(jten=.0012, jnaga=.0034, jlady=.0016, jmaru=.0008).items():
    t_ = T[k_]; h_ = dict(t_['head']); h_['tip'] = h_.get('tip', BASE['tip'])-d_; a_ = h_['ala']; h_['ala'] = (a_[0], a_[1], a_[2]*.55, a_[3]*.3); st_ = dict(t_['st']); b_ = st_['brow']; x0 = b_['pts'][0][0]
    st_['brow'] = dict(pts=[(x0+(x-x0)*.86, y) for x, y in b_['pts']], th=[v*(1.12 if k_ != 'jlady' else 1.) for v in b_['th']]); T[k_] = {**t_, 'head': h_, 'st': st_}
F.TYPES.update(T)
def shade(m, H):          # あごの下の影: 首の上のほうは、いつも影にする
    n = m['R'].P0.shape[0]; P = m['R'].P0; dn = H.neck(P); df = H.full(P); on = ss(.002, .008, df)*(1-ss(.0020, .0050, np.abs(dn)))          # 首の面(頭の立体から離れている所)
    f = m['f']; f = f[(f < n).all(1)]; e = np.concatenate([f[:, [0, 1]], f[:, [1, 2]], f[:, [2, 0]]]); e = np.concatenate([e, e[:, ::-1]]); cn = np.bincount(e[:, 0], minlength=n).clip(1); al = m['col'][:n, 3].astype(float)
    for _ in range(14): al = al*.4+.6*np.bincount(e[:, 0], weights=al[e[:, 1]], minlength=n)/cn          # 暗がりの量をならす(ほほやあごに、しみのような影を出さない)
    m['col'][:n, 3] = al
    U = H.P['U']; ax = np.abs(P[:, 0]); y0 = H.P['ey']-1.0*U-.040+.42*ax          # 影の下のはし。まん中が低い
    s = on*ss(y0-.003, y0+.003, P[:, 1])*(P[:, 2] > -.045); m['col'][:n, 3] = np.minimum(m['col'][:n, 3], 1-.80*s)
    V = np.asarray(m['v'], float); y = V[:n, 1]; q = on*(1-.21*ss(H.P['ey']-1.05*U, H.P['ey']-1.35*U, y)*(1-ss(-.150, -.185, y)))+(1-on); ax_ = -.020-.016*np.clip((-.060-y)/.155, 0, 1); V[:n, 0] *= q; V[:n, 2] = ax_+(V[:n, 2]-ax_)*q; m['v'] = V.astype(np.asarray(m['v']).dtype); return m          # 首を少し細くする(えりに入る所は元の太さ)
if __name__ == '__main__':
    import time
    for n in sys.argv[1:]: t0 = time.time(); a, e = n.split('_'); m = shade(F.build(a, e), F.headof(a)); s = F.write(os.environ.get('OUTDIR', '/tmp/claude-0/s/007426715279/scratchpad/fc/m/people')+f'/face_{n}.bin', m); print(n, len(m['v']), len(m['f']), s//1024, 'KB', round(time.time()-t0, 1), 's')
