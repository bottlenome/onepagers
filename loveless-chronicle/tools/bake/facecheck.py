"""顔の物差し。焼き上がった顔(assets/models/people/face_*.bin)を、正面・斜め35度・真横から見た影絵にして、形の割合を測る。

    python facecheck.py              ゲームの顔ぜんぶ
    python facecheck.py girl boy     顔の型を選ぶ
    python facecheck.py -d <置き場>   別の場所に焼いた顔を測る

何を測り、なぜその範囲なのかは docs/face-check.md にある。必ず守る項目が外れたら、終わりの番号を 1 にする。"""
import gzip, json, os, sys
import numpy as np
from numba import njit
A = np.array; ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../assets/models/people')
PX, N, DY = 4000., 1200, -.020          # 1m あたりの点の数、絵の大きさ、目の高さからの絵の中心
SKIN, WHITE, IRIS, LASH, BROW, MOUTH = 1, 2, 3, 4, 5, 6

def load(path):
    b = gzip.open(path).read(); h = int.from_bytes(b[:4], 'little'); H = json.loads(b[4:4+h]); o = 4+h; n = H['v']; at = H['at']; g = lambda k, t, c: np.frombuffer(b, t, n*c, o+at[k]).reshape(n, c)
    return dict(v=g('pos', '<f4', 3).astype(float), uv=g('uv', '<i2', 2)/32767*.12, col=g('col', 'u1', 4)/255., lay=g('lay', 'u1', 1)[:, 0].astype(int), f=np.frombuffer(b, '<u2', H['i'], o+at['idx']).reshape(-1, 3).astype(np.int64), eye=H['eye'])

@njit(cache=True)
def raster(P, F, L, U, C, Zm, half, eye):          # 面を奥行きつきで塗る。色は種別の番号
    I = np.zeros((N, N), np.uint8); D = np.full((N, N), -1e9)
    for t in range(len(F)):
        a, b, c = F[t]; x0, y0, x1, y1, x2, y2 = P[a, 0], P[a, 1], P[b, 0], P[b, 1], P[c, 0], P[c, 1]; ar = (x1-x0)*(y2-y0)-(x2-x0)*(y1-y0)
        if abs(ar) < 1e-9: continue
        for j in range(max(int(np.ceil(min(y0, y1, y2)-.5)), 0), min(int(np.floor(max(y0, y1, y2)-.5)), N-1)+1):
            for i in range(max(int(np.ceil(min(x0, x1, x2)-.5)), 0), min(int(np.floor(max(x0, x1, x2)-.5)), N-1)+1):
                x, y = i+.5, j+.5; w1 = ((x-x0)*(y2-y0)-(x2-x0)*(y-y0))/ar; w2 = ((x1-x0)*(y-y0)-(x-x0)*(y1-y0))/ar; w0 = 1-w1-w2
                if w0 < -1e-7 or w1 < -1e-7 or w2 < -1e-7: continue
                if w0*Zm[a]+w1*Zm[b]+w2*Zm[c] < half: continue
                d = w0*P[a, 2]+w1*P[b, 2]+w2*P[c, 2]
                if d <= D[j, i]: continue
                D[j, i] = d; l = L[a]; k = 1
                if l == 1:
                    u, v, r = w0*U[a, 0]+w1*U[b, 0]+w2*U[c, 0], w0*U[a, 1]+w1*U[b, 1]+w2*U[c, 1], w0*C[a, 0]+w1*C[b, 0]+w2*C[c, 0]
                    k = 3 if ((u+.0018)/eye[0])**2+((v-.0002)/eye[1])**2 < 1 else 2
                    if r*.04-.02-v < eye[2]: k = 4
                elif l == 2: k = 4
                elif l == 3: k = 5
                elif l == 4: k = 4 if w0*U[a, 0]+w1*U[b, 0]+w2*U[c, 0] > .05 else 1
                elif 5 <= l <= 7: k = 6
                I[j, i] = k
    return I

def shot(M, yaw, half):
    y = np.radians(yaw); v = M['v']; x, z = v[:, 0]*np.cos(y)-v[:, 2]*np.sin(y), v[:, 0]*np.sin(y)+v[:, 2]*np.cos(y); cy = M['eye']['c'][1]+DY; return raster(np.c_[N/2+x*PX, N/2-(v[:, 1]-cy)*PX, z*PX], M['f'], M['lay'], M['uv'], M['col'], v[:, 2], half, A([*M['eye']['ir'], max(.0006, (M['eye']['ir'][1]-.0118)*.36)]))

def bb(m): ys, xs = np.where(m); return xs.min(), xs.max()+1, ys.min(), ys.max()+1
def off(p, a, b): d = (b-a)/np.hypot(*(b-a)); return (p-a) @ A([d[1], -d[0]])

def measure(M):
    F, Q, P = shot(M, 0, .015), shot(M, 35, -9.), shot(M, 90, -9.); mid = N//2; R = np.zeros((N, N), bool); R[:, mid:] = 1; O = {}
    x0, x1, y0, y1 = bb(((F == WHITE) | (F == IRIS)) & R); ey, ew, eh = (y0+y1)/2, x1-x0, y1-y0; i0, i1, j0, j1 = bb((F == IRIS) & R)
    row = np.arange(N); fr = np.array([np.argmax(r) if r.any() else 9999 for r in P > 0], float); e0 = int(ey); tip = min(range(e0, e0+int(1.1*eh)+90), key=lambda y: (fr[y], y)); ch = next(y for y in range(tip+60, N-12) if fr[y+4]-fr[y] > 14 and fr[y+10]-fr[y] > 30); U = ch-ey; pr = np.c_[fr, row.astype(float)]
    brow = min(range(int(ey-.62*U), int(ey-.12*U)), key=lambda y: fr[y]); chin = min(range(int(ey+.80*U), ch-1), key=lambda y: fr[y]); k = int(.09*U); a, b = pr[tip-k]-pr[tip], pr[tip+k]-pr[tip]
    O['nose_root'] = max(abs(off(pr[y], pr[brow], pr[tip])) for y in range(brow, tip))/U; O['nose_h'] = (np.median(fr[int(ey-.05*U):int(ey+.05*U)])-fr[tip])/U; O['nose_ang'] = np.degrees(np.arccos(a @ b/np.hypot(*a)/np.hypot(*b))); O['brow_d'] = (fr[brow]-fr[tip])/U; O['chin_d'] = (fr[chin]-fr[tip])/U
    a0, a1, b0, b1 = bb((P == IRIS) | (P == WHITE)); O['eye_d'] = (a0-fr[tip])/U; O['eye_side'] = (a1-a0)/(b1-b0)
    half = lambda y: np.where(F[int(y)] > 0)[0].max()-mid+.5; we = half(ey); O['mouth_y'] = ((N/2-(M['eye']['m'][0]-M['eye']['c'][1]-DY)*PX)-ey)/U
    O['eye_w'] = ew/(2*we); O['eye_gap'] = 2*(x0-mid)/ew; O['eye_h'] = eh/ew; O['iris_w'] = (i1-i0)/ew; w, i = ((F == WHITE) & R).sum(), ((F == IRIS) & R).sum(); O['white'] = w/(w+i)
    th = ((F == LASH) & R)[:int(ey+eh*.25)].sum(0)[x0:x1]; O['lash'] = th[th > 0].mean()/eh; bt = ((F == BROW) & R).sum(0); bt = bt[bt > 0]; O['brow_t'] = np.percentile(bt, 95)/np.median(bt)
    for n, q in (('cheek', .50), ('jaw', .70), ('chin_w', .85)): O[n] = half(ey+q*U)/we
    g = Q > 0; far = np.array([np.argmax(r) if r.any() else np.nan for r in g], float); c0, c1 = min(range(int(ey-.55*U), int(ey-.1*U)), key=lambda y: far[y]), min(range(int(ey+.12*U), int(ey+.62*U)), key=lambda y: far[y]); e = lambda y: A([far[y], y]); O['turn_dip'] = max(abs(off(e(y), e(c0), e(c1))) for y in range(c0, c1))/U
    fe = np.where(((Q == WHITE) | (Q == IRIS)).any(0))[0]; s = np.where(np.diff(fe) > 8)[0]; O['turn_eye'] = (fe[s[0]]-fe[0]+1)/(fe[-1]-fe[s[0]+1]+1) if len(s) else np.nan
    return O

# (名, 説明, 女の範囲, 男の範囲, 必ず守るか)
ITEMS = [
    ('nose_h', '鼻の高さ', (.19, .24), (.16, .22), 1), ('nose_root', '鼻の付け根のくぼみ', (.16, .20), (.12, .18), 1), ('nose_ang', '鼻先の角度(度)', (85, 104), (90, 108), 1),
    ('eye_d', '目の奥まり(鼻先から)', (.30, .36), (.29, .35), 1), ('eye_side', '横から見た目の幅÷高さ', (.40, .70), (.50, 1.05), 1), ('brow_d', 'おでこの引き(鼻先から)', (.09, .14), (.09, .14), 0), ('chin_d', 'あごの引き(鼻先から)', (.18, .27), (.22, .32), 1),
    ('mouth_y', '口の高さ(目0〜あご1)', (.60, .67), (.60, .67), 1), ('eye_w', '目の幅÷顔の幅', (.22, .26), (.20, .26), 1), ('eye_gap', '目と目の間÷目の幅', (1.00, 1.45), (1.00, 1.55), 1), ('eye_h', '目の高さ÷幅', (.55, .92), (.30, .62), 1),
    ('iris_w', 'ひとみの幅÷目の幅', (.60, .78), (.50, .70), 1), ('white', '白目の割合', (.18, .34), (.28, .46), 1), ('lash', '上まつ毛の太さ÷目の高さ', (.17, .30), (.15, .34), 1), ('brow_t', '眉の太さの変化', (1.20, 1.65), (1.15, 1.70), 1),
    ('cheek', '輪郭: 鼻の下の幅', (.79, .86), (.76, .88), 1), ('jaw', '輪郭: 口の横の幅', (.60, .70), (.56, .74), 1), ('chin_w', '輪郭: あごの幅', (.36, .49), (.40, .56), 1),
    ('turn_dip', '斜め: 目の所のへこみ', (.011, .070), (.011, .070), 1), ('turn_eye', '斜め: 遠い目÷近い目', (.51, .62), (.50, .64), 1)]
MEN = ('boy', 'prince', 'big', 'man', 'oldm'); FREE = ('kid', 'oldm', 'oldf'); STERN = ('man', 'big'); EYE = ('eye_side', 'eye_w', 'eye_gap', 'eye_h', 'nose_ang', 'lash', 'brow_t')          # 子どもと年より、いかつい男の目と鼻は、わざと割合を崩しているので、数字は見るだけ
free = lambda t, k: t in FREE or (t in STERN and k in EYE) or (t == 'big' and k in ('jaw', 'chin_w'))          # 大柄は、えらを張らせている
def judge(t, k, v): r = dict((i[0], i[3 if t in MEN else 2]) for i in ITEMS)[k]; return r[0]-1e-9 <= v <= r[1]+1e-9

if __name__ == '__main__':
    a = sys.argv[1:]; d = ROOT          # -: 範囲の外だが、わざと外している顔
    if '-d' in a: i = a.index('-d'); d = a[i+1]; del a[i:i+2]
    T = a or ['girl', 'lady', 'boy', 'prince', 'man', 'big', 'kid', 'oldf', 'oldm']; D = {t: measure(load(os.path.join(d, f'face_{t}_h.bin'))) for t in T}; bad = 0
    pad = lambda s, n: s+' '*max(n-sum(2 if ord(c) > 255 else 1 for c in s), 0); print(pad('項目', 26), pad('女の範囲', 12), pad('男の範囲', 12), ' '.join(f'{t:>8}' for t in T))
    f = lambda v: f'{v:.0f}' if v > 20 else f'{v:.2f}' if v >= .1 else f'{v:.3f}'
    for k, nm, w, m, must in ITEMS:
        o = []
        for t in T: ok = judge(t, k, D[t][k]); bad += must and not ok and not free(t, k); o.append(f"{f(D[t][k])+('' if ok else '-' if free(t, k) else '*'):>8}")
        print(pad(nm+('' if must else '(目安)'), 26), pad('〜'.join(map(f, w)), 12), pad('〜'.join(map(f, m)), 12), ' '.join(o))
    print('OK 顔の物差し' if not bad else f'NG {int(bad)}件(* が範囲の外)'); sys.exit(1 if bad else 0)
