# 顔と髪をぜんぶ作り直して、ゲームの素材へ入れる: python3 all.py [出力先] [顔 …]
import os, subprocess, sys; from concurrent.futures import ThreadPoolExecutor
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); from people import FACE
HAIR=('tied','pony','short','swept','bob','back','veil','long')
if __name__=='__main__':
    out=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'../../assets/models/people'); only=sys.argv[2:]; J=[dict(FACE=f) for f in FACE]+[dict(HAIR=h) for h in HAIR if h in ('tied',) or os.path.exists(os.path.join(here,'hair_'+h+'.py'))]; J=[j for j in J if not only or set(j.values())&set(only)]
    def run(j): return subprocess.run([sys.executable,os.path.join(here,'build.py'),out],env=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',**j),capture_output=True,text=True)
    with ThreadPoolExecutor(4) as T:
        for j,q in zip(J,T.map(run,J)): print(j,q.stdout.strip() or q.stderr[-600:])
