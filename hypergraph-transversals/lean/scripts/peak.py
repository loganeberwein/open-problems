import subprocess, sys, os, time, ctypes
from ctypes import wintypes
class PMC(ctypes.Structure):
    _fields_ = [('cb', wintypes.DWORD), ('pf', wintypes.DWORD)] + [(n, ctypes.c_size_t) for n in
        ('PeakWS', 'WS', 'qpp', 'qp', 'qpnp', 'qnp', 'PageFile', 'PeakPageFile')]
env = dict(os.environ)
env['LEAN_PATH'] = subprocess.run(['lake', 'env', 'printenv', 'LEAN_PATH'], capture_output=True, text=True).stdout.strip()
lean = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean.exe')
for f in sys.argv[1:]:
    t = time.time()
    p = subprocess.Popen([lean, f], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    out = p.communicate(timeout=900)[0]
    c = PMC(); c.cb = ctypes.sizeof(c)
    ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(int(p._handle)), ctypes.byref(c), c.cb)
    print(f, 'peak %dMB commit %dMB time %.0fs exit %d' % (c.PeakWS >> 20, c.PeakPageFile >> 20, time.time() - t, p.returncode), out[:300], flush=True)
