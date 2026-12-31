# 覆面を、短くした顔の鼻先に当たらない分だけ前へ出す(形は変えない)
import sys, os; sys.path.insert(0, '/home/user/onepagers/loveless-chronicle/tools/bake')
import inspect, hats; from sdf import write_bin
src = open(hats.__file__).read(); a = "4.2+1.2*np.sin(np.pi*tt))"; assert src.count(a) == 1
exec(compile(src.replace(a, "4.2+1.2*np.sin(np.pi*tt)+4.5*np.exp(-(aa/15)**2)*np.exp(-((tt-.86)/.20)**2))"), hats.__file__, 'exec'), hats.__dict__)
m = hats.bake('mask'); write_bin('/tmp/claude-0/s/007426715279/scratchpad/fc/m/people/gear_mask.bin', {'gear_mask': m}, {}); print('mask', len(m['v']))
