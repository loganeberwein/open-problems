# Numerical check of the finite inequalities used in the proof of Lemma D5 (notes, Section G). Extent = smallest square with tilt phi holding the points.
import numpy as np
PH=np.concatenate([np.linspace(-np.pi/4,-1e-3,1500),np.linspace(1e-3,np.pi/4,1500)])
def ext(pts,ph):
    c,s=np.cos(ph)[:,None],np.sin(ph)[:,None];x,y=np.array(pts).T
    u=c*x+s*y;n=-s*x+c*y;return np.maximum(np.ptp(u,axis=1),np.ptp(n,axis=1))
A=np.linspace(1e-3,np.sqrt(2)-1,300);w={}
def rec(k,v):w[k]=min(w.get(k,9),v)
for a in A:
    x=2*a/(1+a);k=a*a/(1-a*a)
    rec('core, C one way',(ext([(1,1),(1,1+x),(2,1),(2,2-a)],PH).min()-1)/a**2)
    rec('core, C other way',(ext([(2,1),(2,1+x),(1,1),(1,2-a)],PH).min()-1)/a**2)
    rec('long A, C one way',(ext([(1,1),(1+x,1),(1+k,2),(2-a,2)],PH).min()-1)/a**2)
    rec('long A, C other way',(ext([(1,1),(2-a,1),(1+k,2),(1+x,2)],PH).min()-1)/a**2)
c,s=np.cos(PH),np.abs(np.sin(PH));rec('Lemma U: 1-(c+s-cs)',(1-(c+s-c*s)).min())
# R3 trapezoid: t1+t2>=2
g=np.linspace(0,np.sqrt(2)-1,400);rec('R3: 1-(1+a^2)/(1+a)',(1-(1+g*g)/(1+g)).min())
for q,v in w.items():print(f'{q:28s} min margin {v:.5f}')
