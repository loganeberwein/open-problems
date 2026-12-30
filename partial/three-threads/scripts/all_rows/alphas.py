from sym8 import *
def al(top,X,Y,P,R):
    ref=tuple(x-2 for x in top);V=[red(z_,ref) for z_ in (X,Y,P,R)];D=det(V[1],V[2],V[3]);return factor((det(V[0],V[2],V[3])/D).as_expr())
T1=(a,b,b);H=Om(T1,T1,z);p=(box(T1,T1,z,[b+1,b+1,b+2]),box(T1,T1,z,[b+1,1,2]))
print('abb1',al(T1,Om((a-1,b,b),T1,(1,0,0)),H,*p));print('abb3',al(T1,Om((a,b,b-1),T1,(0,0,1)),H,*p))
T2=(a,a,b);H=Om(T2,T2,z);p=(box(T2,T2,z,[a+1,a+1,a+2]),box(T2,T2,z,[a+1,1,2]))
print('aab3',al(T2,Om((a,a,b-1),T2,(0,0,1)),H,*p));print('aab2',al(T2,Om((a,a-1,b),T2,(0,1,0)),H,*p))
