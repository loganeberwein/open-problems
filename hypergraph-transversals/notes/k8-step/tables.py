"""Conjectured lower-bound tables for D = 3n - km over connected critical k-uniform H with Delta<=3, m = 2tau-1.
Keys: odd m <= 9 (exact minima, computed), ('r',j) = every odd m >= 11 with m = j (mod 3).  L(1)=2k, L(3)=Lambda_k are added by steplib.
STRONG = best table the chain examples allow (largest possible); FLOOR = weakest table that still implies Conjecture 12 (2D >= 3k)."""
STRONG={
 8: {5:14,7:13,9:15,('r',0):15,('r',1):16,('r',2):14},
 10:{5:19,7:17,9:18,('r',0):21,('r',1):20,('r',2):19},
 11:{5:20,7:19,9:21,('r',0):21,('r',1):22,('r',2):20},
 12:{5:21,7:21,9:21,('r',0):21,('r',1):21,('r',2):21},
}
FLOOR={
 8: {5:14,7:13,9:15,('r',0):12,('r',1):13,('r',2):14},
 10:{5:19,7:17,9:18,('r',0):15,('r',1):17,('r',2):16},
 11:{5:20,7:19,9:21,('r',0):18,('r',1):19,('r',2):17},
 12:{5:21,7:21,9:21,('r',0):18,('r',1):18,('r',2):18},
}
PROVED={6:{5:12,7:12,9:12,('r',0):12,('r',1):12,('r',2):12}, 7:{5:13,7:14,9:15,('r',0):15,('r',1):14,('r',2):16},
        9:{5:18,7:18,9:18,('r',0):18,('r',1):18,('r',2):18}}
def entry(tab,k,m):
    if m==1: return 2*k
    if m==3: return 3*((3*k+1)//2)-3*k
    return tab[m] if m<=9 else tab[('r',m%3)]
if __name__=='__main__':
    for name,T in (('STRONG',STRONG),('FLOOR',FLOOR)):
        for k,t in T.items():
            for c,v in t.items():
                mr=c%3 if isinstance(c,int) else c[1]
                assert (v+k*mr)%3==0, (name,k,c,v)
                assert 2*v>=3*k, (name,k,c,v)
    print('tables consistent: residues D = -km (mod 3) and 2D >= 3k')
