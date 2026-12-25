"""Check every certificate with the Lean kernel. Run in this directory after `tar xJf cert.tar.xz` (files in ./cert):
    lean -o KernelLrat.olean KernelLrat.lean && python3 validate.py cert && python3 check_all.py"""
import subprocess,glob,os,sys
from concurrent.futures import ThreadPoolExecutor
def one(c):
    p=c.replace(os.sep,'/');f='T_'+os.path.basename(c)+'.lean';open(f,'w').write(f'import KernelLrat\nlrat_unsat foo "{p}.cnf" "{p}.lrat"\n#print axioms foo\n')
    r=subprocess.run(['lean','-s','1000000',f],env=dict(os.environ,LEAN_PATH='.'),capture_output=True,text=True);os.remove(f)
    return c,r.returncode==0 and 'depends on axioms: [propext, Classical.choice, Quot.sound]' in r.stdout,(r.stdout+r.stderr)[:200]
L=sorted((x[:-4] for x in glob.glob('cert/*.cnf')),key=lambda c:os.path.getsize(c+'.lrat'))
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 2) as p: R=list(p.map(one,L))
print(sum(r[1] for r in R),'of',len(R),'accepted');[print(r) for r in R if not r[1]]
