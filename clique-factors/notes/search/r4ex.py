import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from smallchk import finish,K
for name,rem in (('minus 06,57,58,68,25,36,46',{(0,6),(5,7),(5,8),(6,8),(2,5),(3,6),(4,6)}),('minus 25,36,46 only',{(2,5),(3,6),(4,6)})):
    print(name,'| finishing z in Z={5,7,8}:',finish(9,[e for e in K if e not in rem],{5,7,8},2,4))
