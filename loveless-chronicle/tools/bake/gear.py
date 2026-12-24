"""かぶりもの・飾り。頭の骨に固定する"""
from figure2 import *
GEAR = {}
def gear(name, kinds='AB'):
    def d(fn): GEAR[name] = (fn, kinds); return fn
    return d
def h(f, x, y, z): return f.B.H + A3((x, y, z))
def g(f, d, tris, slot, surf='cloth', **k): f.add(d, tris, slot, surf, rigid='head', **{**dict(step=.005, tone=.5), **k})
@gear('hat_mage')
def hat_mage(f):     # 折り紙のような三角帽子。ふちに墨の書き込み
    c = h(f, 0, .070, -.022); tilt = rotm((1, 0, 0), -9); br = S(lambda p: (lambda q: np.maximum(np.sqrt((np.sqrt(q[:, 0]**2+(q[:, 2]*1.02)**2)-.0)**2)-.235, np.abs(q[:, 1]+.075*(np.sqrt(q[:, 0]**2+q[:, 2]**2)/.235)**2*(.25+.9*(q[:, 0]/.235)**2)-.012)-.0055))((p-c) @ tilt))
    cone = tube([c+A3((0, .0, 0)), c+A3((0, .075, -.010)), c+A3((.004, .165, -.045)), c+A3((.020, .235, -.105)), c+A3((.040, .262, -.180)), c+A3((.055, .240, -.232))], [.122, .108, .074, .044, .024, .006]); hd = ell(h(f, 0, .02, -.016), (.106, .118, .124)); g(f, D(.006, U(.012, br, cone), hd), 2600, 'main', 'paper', step=.0056); g(f, D(.004, U(0, tube([c+A3((0, .010, 0)), c+A3((0, .040, -.004))], [.1265, .1195])), hd), 700, 'trim'); g(f, S(lambda p: (lambda q: np.sqrt((np.sqrt(q[:, 0]**2+(q[:, 2]*1.02)**2)-.232)**2+(q[:, 1]+.075*(.25+.9*(q[:, 0]/.235)**2)-.012)**2)-.0075)((p-c) @ tilt)), 1400, 'trim', step=.005)
    t = c+A3((.055, .235, -.236)); g(f, U(.003, ball(t, .011), tube([t, t+A3((.006, -.05, -.006)), t+A3((.002, -.10, -.004))], [.004, .009, .012], .3, (0, 0, 1))), 200, 'trim', step=.0036)
@gear('cap_priest')
def cap_priest(f): e = ell(h(f, 0, .036, -.018), (.103, .110, .118)); g(f, I(.004, e.sh(.005), slab(1, h(f, 0, .072, 0)[1], 9)), 700, 'main'); g(f, I(.003, e.off(.004).sh(.006), slab(1, h(f, 0, .070, 0)[1], h(f, 0, .088, 0)[1])), 500, 'trim'); g(f, ball(h(f, 0, .150, -.018), .011), 80, 'trim')
@gear('circlet')
def circlet(f): e = ell(h(f, 0, .032, -.014), (.1030, .114, .1215)); y = h(f, 0, .058, 0)[1]; g(f, I(.002, e.sh(.004), S(lambda p: np.abs(p[:, 1]-y+(p[:, 2]-f.B.H[2])*.18)-.0055)), 600, 'trim', 'metal', gloss=.9, step=.004); q = h(f, 0, .040, .108); g(f, ell(q, (.010, .015, .007)), 90, 'glow', 'none', em=.45, step=.003)
@gear('helm_kettle', 'A')
def helm_kettle(f): c = h(f, 0, .058, -.014); g(f, D(.005, U(.010, ell(c, (.118, .102, .128)), S(lambda p: (lambda q: np.maximum(np.sqrt(q[:, 0]**2+(q[:, 2]*.95)**2)-.178, np.abs(q[:, 1]+.10*np.maximum(np.sqrt(q[:, 0]**2+q[:, 2]**2)-.10, 0)*1.6)-.004))(p-c-A3((0, .004, 0))))), ell(h(f, 0, .014, -.012), (.110, .130, .120))), 1300, 'metal', 'metal', gloss=.85); g(f, cap(c+A3((0, .10, .0)), c+A3((0, .112, 0)), .012, .008), 80, 'trim', 'metal')
def closed(f, k=1.0, crest=0, horns=0, slot='metal', tone=.46, vis=.0075):
    o = lambda x, y, z: h(f, x*k, y*k, z*k); sh = U(.03, ell(o(0, .026, -.012), (.114*k, .122*k, .126*k)), cap(o(0, -.02, .012), o(0, -.092, .018), .102*k, .080*k), cap(o(0, .02, .060), o(0, -.075, .078), .060*k, .040*k)); inn = ell(o(0, -.01, 0), (.095*k, .12*k, .10*k)); y = o(0, .002, 0)[1]
    slit = S(lambda p: np.maximum(np.maximum(np.abs(p[:, 1]-y+np.abs(p[:, 0])*.10)-vis, np.abs(p[:, 0])-.080*k), -(p[:, 2]-f.B.H[2]))); g(f, D(.004, sh, slit, S(lambda p: np.maximum(np.maximum(np.abs(((p[:, 0]*70) % 1)-.5)/70-.0028, np.abs(p[:, 1]-y+.052*k)-.016), np.maximum(np.abs(p[:, 0])-.048, -(p[:, 2]-f.B.H[2]))))), 2200, slot, 'metal', gloss=.85, tone=tone, step=.0045); g(f, I(.003, sh.off(.004), U(0, S(lambda p: np.maximum(np.abs(p[:, 0])-.0075, -(p[:, 2]-f.B.H[2]+.16))), S(lambda p: np.abs(p[:, 1]-y-.022*k+np.abs(p[:, 0])*.10)-.006))), 1000, 'trim', 'metal', gloss=.85, step=.0045)
    g(f, I(0, sh.off(-.010), S(lambda p: np.maximum(np.maximum(np.abs(p[:, 1]-y)-.012, np.abs(np.abs(p[:, 0])-.034*k)-.020), -(p[:, 2]-f.B.H[2]))), ), 200, 'glow', 'none', em=.9, step=.005)
    if horns: g(f, U(.004, tube([o(.095, .070, -.01), o(.150, .100, -.02), o(.185, .165, -.02), o(.180, .240, .0)], [.026, .022, .014, .003])).mir(), 700, 'trim', 'bone')
    if crest: g(f, U(.003, *[feather(o(0, .10+.045*np.sin(t*1.2), .05-.055*i), (0, .55-.17*i, -.55-.12*i), (0, 1, 0), .20+.02*i, .022, .25) for i, t in enumerate(np.linspace(0, 1.4, 5))]), 900, 'main', 'fur', step=.006)
@gear('helm_knight')
def helm_knight(f): closed(f, 1.02, crest=1)
@gear('helm_dark', 'AC')
def helm_dark(f): closed(f, 1.03, horns=1, tone=.40)
@gear('helm_heath', 'C')
def helm_heath(f):
    closed(f, 1.05, tone=.44); H = f.B.H
    for i, a in enumerate(np.linspace(-1.5, 1.5, 7)): p = H+A3((np.sin(a)*.112, .098, np.cos(a)*.118-.012)); g(f, cap(p, p+A3((np.sin(a)*.020, .070+.030*(i % 2 == 1), np.cos(a)*.016)), .013, .003), 90, 'trim', 'metal', gloss=.7)
@gear('crown', 'A')
def crown(f):
    e = ell(h(f, 0, .050, -.016), (.110, .10, .124)); y = h(f, 0, .076, 0)[1]; pts = S(lambda p: p[:, 1] - (y+.022+.030*np.abs(np.cos(np.arctan2(p[:, 0], p[:, 2]+.016-f.B.H[2])*4))**3)); g(f, I(.002, S(lambda p: np.abs((np.sqrt((p[:, 0]/.108)**2+((p[:, 2]-f.B.H[2]+.016)/.121)**2)-1)*.108)-.004), slab(1, y-.012, 9), pts), 1500, 'trim', 'metal', gloss=.95, step=.0042); g(f, U(0, *[ell(h(f, np.sin(a)*.112, .078, np.cos(a)*.125-.016), (.008, .009, .008)) for a in np.linspace(0, 6.28, 9)[:-1]]), 400, 'main', 'none', gloss=.95, step=.0035)
@gear('crown_laurel', 'A')
def crown_laurel(f):
    V = []; r = np.random.default_rng(5)
    for sx in (-1, 1):
        for i in range(3): a = sx*(.5+.55*i); p = h(f, np.sin(a)*.100, .078, np.cos(a)*.108-.016); d = A3((np.sin(a)*.9, 1.0, np.cos(a)*.35-.25)); V.append(tube([p, p+d*.09, p+d*.17+A3((sx*.03, .02, -.02)), p+d*.24+A3((sx*.02, .07, -.04))], [.013, .010, .007, .002])); q = p+d*.13; V.append(tube([q, q+A3((sx*.06, .05, .02)), q+A3((sx*.075, .11, .02))], [.008, .005, .002]))
    g(f, U(.006, torus(h(f, 0, .070, -.016), .106, .011, (0, 1, -.12)), *V), 1700, 'leather', 'wood', tone=.56, step=.005); L = [feather(h(f, np.sin(a)*.112, .078+.008*np.sin(a*5), np.cos(a)*.120-.016), (np.cos(a)*.8*s_, .7, -np.sin(a)*.8*s_), (np.sin(a), .2, np.cos(a)), .052, .013, .3) for s_ in (-1, 1) for a in np.linspace(.2, 6.0, 12)]; g(f, U(.001, *L), 1700, 'main', 'none', gloss=.5, step=.0042, tone=.62)
@gear('cap', 'AB')
def cap_(f): c = h(f, 0, .060, -.018); g(f, U(.01, I(.006, ell(c+A3((.012, .024, -.010)), (.128, .062, .132)), slab(1, c[1]-.004, 9)), torus(c+A3((0, .006, 0)), .108, .013, (0, 1, 0))), 700, 'main', tone=.46); g(f, feather(c+A3((.10, .02, .01)), (.25, .75, -.7), (0, 1, 0), .15, .014, .3), 200, 'trim')
@gear('bandana', 'ABC')
def bandana(f): e = ell(h(f, 0, .030, -.014), (.1015, .1105, .1195)); y = h(f, 0, .052, 0)[1]; g(f, I(.004, e.sh(.005), S(lambda p: y + (p[:, 2]-f.B.H[2])*.30 - p[:, 1])), 800, 'main', tone=.5); c = h(f, .0, .028, -.132); g(f, U(.005, ball(c, .014), tube([c, c+A3((.02, -.05, -.03)), c+A3((.035, -.11, -.035))], [.008, .015, .010], .3, (0, 0, 1)), tube([c, c+A3((-.015, -.045, -.035)), c+A3((-.02, -.09, -.05))], [.008, .014, .009], .3, (0, 0, 1))), 300, 'main', tone=.46)
@gear('kerchief', 'B')
def kerchief(f): e = ell(h(f, 0, .032, -.018), (.1045, .1120, .1220)); y = h(f, 0, .066, 0)[1]; g(f, I(.004, e.sh(.005), S(lambda p: y + (p[:, 2]-f.B.H[2])*.95 - p[:, 1])), 800, 'sub', tone=.5); c = h(f, 0, -.055, -.115); g(f, U(.006, ball(c, .013), ell(c+A3((.025, -.012, -.005)), (.026, .012, .008)), ell(c+A3((-.025, -.012, -.005)), (.026, .012, .008))), 260, 'sub')
@gear('hood', 'AB')
def hood(f): e = U(.03, ell(h(f, 0, .022, -.022), (.120, .130, .142)), cap(h(f, 0, -.04, -.03), h(f, 0, -.13, -.03), .112, .118)); op = U(.03, ell(h(f, 0, -.012, .110), (.082, .098, .095)), cap(h(f, 0, -.10, .09), h(f, 0, -.17, .10), .060, .070)); g(f, D(.012, e.sh(.007), op), 1700, 'main', tone=.46, step=.006)
@gear('mask', 'AB')
def mask(f): y = h(f, 0, -.030, 0)[1]; g(f, I(.004, f.B.skull.off(.0055), S(lambda p: np.maximum(p[:, 1]-y-.012*np.exp(-(p[:, 0]/.02)**2), h(f, 0, -.135, 0)[1]-p[:, 1])), slab(2, f.B.H[2]-.03, 9)), 900, 'sub', tone=.46, step=.0045)
@gear('glasses', 'AB')
def glasses(f): q = lambda sx: h(f, sx*.0365, -.012, .116); g(f, U(.001, *[torus(q(sx), .0215, .0022, (sx*.16, .05, 1)) for sx in (-1, 1)], cap(h(f, -.013, -.008, .1185), h(f, .013, -.008, .1185), .0018), *[tube([h(f, sx*.058, -.008, .112), h(f, sx*.092, .0, .050), h(f, sx*.098, .0, -.02)], [.0018]*3) for sx in (-1, 1)]), 1100, 'trim', 'metal', step=.0021, gloss=.9)
@gear('flower', 'B')
def flower(f):       # リラの髪飾り(四弁の花房)
    r = np.random.default_rng(2); P = []; c0 = h(f, .096, .058, .030)
    for i in range(17):
        o = r.normal(size=3)*A3((.010, .021, .020)); c = c0+A3(o); n = A3((.95, .35, .35))+A3(r.normal(size=3))*.35; n = n/np.linalg.norm(n); u = np.cross(n, (0, 1, 0)); u /= np.linalg.norm(u); v = np.cross(n, u)
        for k in range(4): a = k*np.pi/2+i; d = u*np.cos(a)+v*np.sin(a); P.append(ell(c+A3(d)*.0085, (.0078, .0042, .0025), A3(np.stack([d, np.cross(n, d), n], 1))))
    g(f, U(.0012, *P), 2600, 'sub', 'none', step=.0026, tone=.62); g(f, U(.001, *[feather(c0+A3((0, -.01, .0)), d, (1, 0, 0), .060, .014, .3) for d in ((.3, -.6, .9), (.3, -.7, -.8), (.4, .9, -.5))]), 420, 'trim', 'none', step=.0036, tone=.42)
@gear('horns', 'AC')
def horns_(f): g(f, U(.005, tube([h(f, .055, .085, .02), h(f, .100, .125, .0), h(f, .140, .115, -.05), h(f, .150, .060, -.075), h(f, .125, .025, -.05)], [.024, .023, .018, .012, .003])).mir(), 900, 'trim', 'bone', tone=.4)
@gear('bandit', 'AC')
def bandit(f): e = ell(h(f, 0, .030, -.014), (.1015, .1105, .1195)); y = h(f, 0, .060, 0)[1]; g(f, I(.004, e.sh(.006), S(lambda p: np.abs(p[:, 1]-y-(p[:, 2]-f.B.H[2])*.12)-.017)), 700, 'main'); 
