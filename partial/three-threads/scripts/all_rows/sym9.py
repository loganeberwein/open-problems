from sym8 import *
T2=(a,a,b);H=Om(T2,T2,z);A2=Om((a,a-1,b),T2,(0,1,0));p0=box(T2,T2,z,[a+1,a+1,a+2]);e=box(T2,T2,z,[0,1,a+1])
run('aab row2: P={a+1,a+1,a+2}, E={0,1,a+1}',T2,A2,H,p0,e)
ref=tuple(x-2 for x in T2);V=[red(q,ref) for q in (A2,H,p0,e)];print('alpha',factor((det(V[0],V[2],V[3])/det(V[1],V[2],V[3])).as_expr()))
