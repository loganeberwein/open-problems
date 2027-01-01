"""Writes the 68 final cases of the tiny-tilt theorem (Section T) as Lean files AffTinyC<k>.lean.  python3 tiny_cases_lean.py OUTDIR"""
import sys
OUT=sys.argv[1] if len(sys.argv)>1 else '.'
sys.argv=['x']
from math import gcd
import tiny_tilt_bounds as Z
import tiny_tilt_list as LS
from tiny_tilt_bounds import Q,P,H,lam,bn,bf
T=Q(1,64);W=10000
iv=lambda v,i:v[i] if 0<=i<12 else 0
N=lambda j:iv(bn,j)
F=lambda j:iv(bf,j)
lv=lambda j:iv(lam,j)          # j = height index b; Lean linv (b+7)
SL=lambda j:sum(lv(i) for i in range(0,max(0,j)))
gj={0:528,6:3594,10:199,11:4165,12:1514}
def num(x):
    x=Q(x);return f'{x.numerator}' if x.denominator==1 else f'{x.numerator}/{x.denominator}'
def par(x):
    s=num(x);return f'({s})' if ('/' in s or '-' in s) else s
def poly(f,vs=('q','d','t')):
    o=[]
    for k in sorted(f):
        c=Q(f[k])*W
        if c==0:continue
        m=''.join(f' * {v} ^ {e}' for v,e in zip(vs,k) if e)
        o.append(f'{par(c)}{m}')
    return ' + '.join(o) if o else '0'
def evalst(l):
    m=1
    for c in l:
        for x in c:m=m*Q(x).denominator//gcd(m,Q(x).denominator)
    return '['+', '.join('(%d, %d, %d)'%tuple(int(x*m) for x in c) for c in l)+']'
cN=lambda n:f'(({n} : ℕ) : ℝ)'
SG='(1 + t ^ 2)';PP='(1 - t ^ 2)'
DEC='(by decide +kernel)'
class Case:
    """one arithmetic lemma: facts (name, statement, proof), polynomial bounds, combination"""
def ends(f,box,pair,uq):
    """Lean proof that f(q,d,t) ≤ 0 on the box; returns text of a `have`"""
    f0=P({k:v for k,v in f.items() if k[1]==0});f1=P({(k[0],0,k[2]):v for k,v in f.items() if k[1]==1})
    assert all(k[1]<=1 for k in f if f[k]!=0)
    qa,qb=box[0]
    ev=lambda h:(f'evalP_nonpos (a := {num(qa)}) (b := {num(qb)}) (l := {evalst(LS.split(h))}) (by decide +kernel) '
      + ('(q := q) (t := t) (by push_cast; linarith) (by push_cast; linarith)' if not uq else '(q := 0) (t := t) (by norm_num) (by norm_num)')+' t0.le t1')
    if not f or all(v==0 for v in f.values()):return f'(le_refl (0 : ℝ))',None
    if pair or all(v==0 for v in f1.values()):
        assert LS.ok(LS.split(f),qa,qb)
        return f'by\n      have A := {ev(f)}\n      simp only [evalP] at A; push_cast at A\n      linarith',None
    a,b=box[1];o=[]
    h=Z.dends(f,box,False)
    for x in h:assert LS.ok(LS.split(x),qa,qb),(box,)
    out_a,out_b=a==Q(-1,2),b==Q(1,2)
    Ls=f'(-(1 / 2)) * {SG} + t * (1 - t)' if out_a else f'{par(a)} * {SG}'
    Hs=f'1 / 2 * {SG} - t * (1 - t)' if out_b else f'{par(b)} * {SG}'
    s=f'''by
      have A := {ev(h[0])}
      have B := {ev(h[1])}
      simp only [evalP] at A B; push_cast at A B
      have C := aff_end (f0 := {poly(f0)}) (f1 := {poly(f1)}) (d := d) (σ := 1 + t ^ 2) (L := {Ls}) (H := {Hs}) (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith'''
    return s,None
def nearcase(b,pair,box,nm,V,fs,idx):
    """text of the arithmetic lemma for one box; V = chosen alternative of slopes"""
    be=b+7;name=f"ar_{'p' if pair else 's'}{be}_{idx}"
    f2=[]
    full=[(n,b+i) for n,i in(('R1',1),('R0',0),('S1',-1))]
    hy=[]
    for n,j in full:
        if 0<=j<12:hy.append((f'f{n}',f"{n} * E ≤ ({cN(N(j))} + {cN(F(j))}) / 2 * E + {cN(max(N(j),F(j)))} * (2 * t ^ 2 * {SG})"))
        else:hy.append((f'f{n}',f'{n} * E ≤ 0'))
    jt,jb=b+2,b-2;inn=lambda j:0<=j<12
    lp=f'((q - t) * {SG} ^ 2)';lm=f'((1 - q) * {SG} ^ 2)'
    top=bot=None
    if nm=='union':
        MN=max(N(jt),N(jb));MF=max(F(jt),F(jb));m=max(min(N(jt),N(jb)),min(F(jt),F(jb)))
        hy.append(('fU',f'(S2 + R2) * E ≤ ({cN(MN)} + {cN(MF)}) / 2 * E + {cN(m)} * (t * E)'))
    else:
        if not inn(jt):hy.append(('fR2','R2 * E ≤ 0'))
        elif nm=='full-top':hy.append(('fR2',f'R2 * E ≤ ({cN(N(jt))} + {cN(F(jt))}) / 2 * E - {cN(min(N(jt),F(jt)))} * (E - {lp})'))
        else:hy.append(('fR2',f'R2 * E ≤ {cN(max(N(jt),F(jt)))} * {lp}'))
        if not inn(jb):hy.append(('fS2','S2 * E ≤ 0'))
        elif nm=='full-bottom':hy.append(('fS2',f'S2 * E ≤ ({cN(N(jb))} + {cN(F(jb))}) / 2 * E - {cN(min(N(jb),F(jb)))} * (E - {lm})'))
        elif nm=='zone':
            g=cN(F(jb))
            if pair:hy.append(('fS2',f'S2 * E ≤ {g} * 0 ∨ S2 * E ≤ {g} * (t * E + t * {SG} + t ^ 2 * {SG} + (1 - q) * {SG} ^ 2 - 1 / 4 * E)'))
            else:
                l=f'((11 / 4 - d) * E + t * {SG} + 2 * t ^ 2 * (2 * q - 1 - t) - {SG} ^ 2 / 2)'
                hy.append(('fS2',f'S2 * E ≤ 0 ∨ S2 * E ≤ {g} * (5 / 2 * E - {l}) ∨ S2 * E ≤ {g} * ({l} + (1 - q) * {SG} ^ 2 - 3 * E) ∨ S2 * E ≤ {g} * ((1 - q) * {SG} ^ 2 - 1 / 2 * E)'))
        else:hy.append(('fS2',f'S2 * E ≤ {cN(max(N(jb),F(jb)))} * {lm}'))
    # areas
    for j in gj:
        i=j-b;n=f'D{j}'
        if i<=-3:s=f'0 ≤ {n} * E'
        elif i==-2:s=f't * (1 - q) ^ 2 * {SG} ≤ {n} * E'
        elif i<=1:s=f'1 / 2 * E + {par(Q(i,4))} * {SG} ^ 2 - t * (2 * q - 1 - t) * {SG} ≤ {n} * E'
        elif i==2:s=f'E - t * (q - t) ^ 2 * {SG} ≤ {n} * E'
        else:s=f'E ≤ {n} * E'
        hy.append((f'f{n}',s))
    ww=f't * (2 * q - 1 - t) * {PP}'
    if pair:R=f'({ww} + t * (3 * t - 1) * {SG})';Rp=f'({ww} - t * (3 * t - 1) * {SG})'
    else:R=f'({ww} + 2 * d * t * {SG} + t ^ 2 * {SG})';Rp=f'({ww} + 2 * d * t * {SG} - t ^ 2 * {SG})'
    mx=max(lv(j) for j in V['set']) if pair else 0
    hy.append(('fV',f'VV * E = U - U\'' if not pair else f'VV * E ≤ U - U\' + {cN(mx)} * (t * E)'))
    kk=lambda u,j,r:f'(0 ≤ {r} ∧ {u} = {cN(SL(j))} / 4 * E + {cN(lv(j))} * {r}) ∨ ({r} ≤ 0 ∧ {u} = {cN(SL(j))} / 4 * E + {cN(lv(j-1))} * {r})'
    hy.append(('fT',kk('U',b+2,R)));hy.append(('fB',kk("U'",b-2,Rp)))
    qa,qb=box[0];da,db=box[1]
    st=f'theorem {name} {{t q d E R2 R1 R0 S1 S2 VV U U\' D0 D6 D10 D11 D12 : ℝ}} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = {SG} * {PP})\n    (qa : {num(qa)} ≤ q) (qb : q ≤ {num(qb)})'
    if not pair:
        st+=f' (da : '+(f'(-(1 / 2)) * {SG} + t * (1 - t) ≤ d * {SG}' if da==Q(-1,2) else f'{num(da)} * {SG} ≤ d * {SG}')+')'
        st+=f' (db : '+(f'd * {SG} ≤ 1 / 2 * {SG} - t * (1 - t)' if db==Q(1,2) else f'd * {SG} ≤ {num(db)} * {SG}')+')'
    for n,s in hy:st+=f'\n    ({n} : {s})'
    st+='\n    : (R2 + R1 + R0 + S1 + S2 + VV + (10000 - (528 * D0 + 3594 * D6 + 199 * D10 + 4165 * D11 + 1514 * D12))) * E ≤ 10000 * E := by\n'
    st+='  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at *\n'
    st+=f'  have hE2 : t * E = t * ({SG} * {PP}) := by rw [hE]\n'
    if nm=='zone' and not pair:st+=f'  have hE3 : d * E = d * ({SG} * {PP}) := by rw [hE]\n'
    # polynomials: fs[(row option, top slope, bottom slope)]
    pn={}
    for n,(key,f) in enumerate(fs.items()):
        body,_=ends(f,box,pair,False)
        st+=f'  have P{n} : {poly(f)} ≤ 0 := {body}\n';pn[key]=f'P{n}'
    def pick(av,want):return want if want in av else av[0]
    rows=sorted({k[0] for k in fs});tops=V['top'];bots=V['bot']
    ro=['h | h' ,'h | h | h | h'][not pair] if nm=='zone' else None
    st+='  rcases fT with ⟨r, u⟩ | ⟨r, u⟩ <;> rcases fB with ⟨r\', u\'⟩ | ⟨r\', u\'⟩\n'
    for tw in(1,0):
        for bw in(1,0):
            pt=pick(tops,tw);pb=pick(bots,bw)
            if nm!='zone':st+=f'  · linarith [{pn[0,pt,pb]}]\n'
            else:
                st+=f'  · rcases fS2 with {ro}\n'
                for o in range(2 if pair else 4):st+=f'    · linarith [{pn[o,pt,pb]}]\n'
    return name,st+'\n',hy
def vertalt(b,pair,j0):
    """alternatives of slopes: list of (tops, bots) and the polynomials"""
    if pair:z1=Z.wE-Z.K+3*Z.t*Z.K;z2=Z.wE+Z.K-3*Z.t*Z.K
    else:z1=Z.wE+2*Z.d*Z.K+Z.t*Z.K;z2=Z.wE+2*Z.d*Z.K-Z.t*Z.K
    top,bot=b+2,b-2;base=(Z.LL(top)-Z.LL(bot))*Z.E
    S=None
    if pair:S=[j for j in range(b-3,b+3) if j0 is None or j in j0];base=base+Z.t*Z.E*max(Z.l(j) for j in S)
    def alts(j,up):
        a,c=lv(j-1),lv(j)
        if a==c:return [[0]] if False else [[1]]
        return [[1,0]] if (c>a)==up else [[0],[1]]
    out=[]
    for X in alts(top,True):
        for Y in alts(bot,False):
            d={(x,y):base+Z.t*z1*Z.l(top if x else top-1)-Z.t*z2*Z.l(bot if y else bot-1) for x in X for y in Y}
            out.append((dict(top=X,bot=Y,set=S),d))
    return out
def nearalts(b,pair,j0):
    """like Z.near, but with labels"""
    sv=Z.vert;Z.vert=lambda *a,**k:[[P()]]
    R=Z.near(b,pair,j0);Z.vert=sv       # rows, areas, -E without the lines
    return [(nm,V,{(r,)+k:fr+v for r,fr in enumerate(frs) for k,v in d.items()}) for nm,frs in R for V,d in vertalt(b,pair,j0)]
def solve(b,pair,box,dep,acc):
    for nm,V,fs in nearalts(b,pair,LS.j0f(b,pair,box)):
        if nm in('union','full-top') and not(0<=b+2<12):continue
        if nm in('union','full-bottom','zone') and not(0<=b-2<12):continue
        if all(LS.ok(LS.split(h),*box[0]) for f in fs.values() for h in Z.dends(f,box,pair)):
            acc.append((box,nm,V,fs));return ('leaf',len(acc)-1)
    assert dep>0,(b,pair,box)
    if pair or box[0][1]-box[0][0]>=box[1][1]-box[1][0]:
        m=(box[0][0]+box[0][1])/2
        if pair and box[0]==(Q(0),Q(1)):m=Q(1,2)+T/2
        return ('q',m,solve(b,pair,[(box[0][0],m),box[1]],dep-1,acc),solve(b,pair,[(m,box[0][1]),box[1]],dep-1,acc))
    m=(box[1][0]+box[1][1])/2
    return ('d',m,solve(b,pair,[box[0],(box[1][0],m)],dep-1,acc),solve(b,pair,[box[0],(m,box[1][1])],dep-1,acc))
def nnf(j):return f'(n := {N(j)}) (g := {F(j)})'
def neartext(b,pair):
    be=b+7;acc=[];tree=solve(b,pair,[(Q(0),Q(1)),(Q(0),Q(0)) if pair else (Q(-1,2),Q(1,2))],11,acc);txt='';D='δ' if pair else 'd'
    x='(13 / 4 - δ)' if pair else '(11 / 4 - d)';hx='(by linarith) (by linarith)'
    names=[]
    for i,(box,nm,V,fs) in enumerate(acc):
        n,s,hy=nearcase(b,pair,box,nm,V,fs,i);txt+=s;names.append(n)
    nm0=f"{'near2' if pair else 'near1'}_{be}"
    y=f'((({be} : ℕ) : ℝ) / 4 + off t q)'
    hyp='(hd : -h0 t ≤ δ ∧ δ ≤ h0 t)' if pair else '(hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t)'
    txt+=f'''theorem {nm0} {{t q {D} : ℝ}} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (q0 : t ≤ q) (q1 : q ≤ 1) {hyp} :
    sideM.win.measure 10000 (openSq 1 ({x}, {y}) (co t) (si t)) ≤ 1 := by
  obtain ⟨E, hE⟩ : ∃ E, E = (1 + t ^ 2) * (1 - t ^ 2) := ⟨_, rfl⟩
  have hh : 0 < h0 t ∧ h0 t ≤ t := hh_bd t0 t1
  have hs : h0 t * (1 + t ^ 2) = t * (1 - t) := by unfold h0; field_simp
  have sg : 0 < 1 + t ^ 2 := by positivity
  have x0 : 2 ≤ {x} := by linarith [hd.1, hd.2]
  have x1 : {x} ≤ 7 / 2 := by linarith [hd.1, hd.2]
  have oo := abs_le.1 (pos_o t0 t1 q0 q1)
  have ob : -h0 t ≤ off t q ∧ off t q ≤ h0 t := off_bd t0 t1 q0 q1
'''
    # full rows
    for n,i,u in(('R1',1,'1 / 4'),('R0',0,'0'),('S1',-1,'-(1 / 4)')):
        a=f'{be} + 1' if i==1 else f'{be} - 1' if i==-1 else f'{be}';j=b+i
        L=f'({x} + Lr t ({u} - off t q)) ({x} + Rr t ({u} - off t q))'
        if 0<=j<12:txt+=f'  have f{n} := rF t0 t1 hE x0 x1 (a := {a}) {j} rfl (by norm_num) (f := {u} - off t q) (by rw [abs_le]; constructor <;> linarith) {nnf(j)} (b := {max(N(j),F(j))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
        else:txt+=f'  have f{n} : rr ({a}) {L} * E ≤ 0 := by rw [rr_out (by norm_num)]; simp\n'
    # lines
    com=f'(β := {be}) (by norm_num) (by norm_num)'
    lt=f'(s := {SL(b+2)}) (a := {lv(b+1)}) (b := {lv(b+2)}) (s\' := {SL(b-2)}) (a\' := {lv(b-3)}) (b\' := {lv(b-2)}) {DEC} {DEC} {DEC} {DEC} {DEC} {DEC}'
    if pair:
        txt+=f'  obtain ⟨U, U\', gV, fT, fB⟩ := vN2 t0 t1 hE q0 q1 {com} {lt}\n'
    else:
        txt+=f'  obtain ⟨U, U\', fV, fT, fB⟩ := vN1 t0 t1 hE q0 q1 {com} (d := d) ⟨by linarith [hd.1], by linarith [hd.2]⟩ {lt}\n'
        txt+=f'  obtain ⟨v1, v2, v3⟩ := v_one t0 t1 (y := {y}) hd\n'
        txt+=f'  have A := near_sum t0 t1 x0 x1 q0 q1 {com} v1 v2 v3\n'
        txt+=f'  have e : vm ({y} + d * ta t - hc t) ({y} + d * ta t + hc t) + vm 0 0 = V1 t {y} d := by unfold vm V1; ring\n  rw [e] at A\n'
    for j in gj:
        i=j-b;ex=f'({j+7} / 4 - {y})'
        if j+7 in(7,13,17,18,19):pass
        eq=f'{ex} = {par(Q(i,4)) if abs(i)!=2 else ("1 / 2" if i==2 else "-(1 / 2)")} - off t q'
        prf='(by push_cast; ring)'
        if i<=-3:txt+=f'  have fD{j} : 0 ≤ low (co t) (si t) {ex} * E := mul_nonneg (lZ t0 t1 _) (E_pos t0 t1 hE).le\n'
        elif i==-2:txt+=f'  have fD{j} := lNB t0 t1 hE q0 q1 (η := {ex}) {prf}\n'
        elif i<=1:txt+=f'  have fD{j} := lNM t0 t1 hE q0 q1 (η := {ex}) (u := {num(Q(i,4))}) {prf} (by norm_num)\n'
        elif i==2:txt+=f'  have fD{j} := lNT t0 t1 hE q0 q1 (η := {ex}) {prf}\n'
        else:txt+=f'  have fD{j} : E ≤ low (co t) (si t) {ex} * E := by rw [lO t0 t1 (by push_cast; linarith [ob.1, ob.2]), one_mul]\n'
    def leaf(i,ind):
        box,nm,V,fs=acc[i];o='';p=' '*ind
        jt,jb=b+2,b-2;inn=lambda j:0<=j<12
        rt=f'(a := {be} + 2) {jt} rfl (by norm_num)';rb=f'(a := {be} - 2) {jb} rfl (by norm_num)'
        base='t0 t1 hE x0 x1 q0 q1'
        extra=[]
        if nm=='union':
            MN=max(N(jt),N(jb));MF=max(F(jt),F(jb));m=max(min(N(jt),N(jb)),min(F(jt),F(jb)))
            o+=f'{p}have fU := rUN {base} (a := {be} - 2) (a\' := {be} + 2) {jb} {jt} rfl (by norm_num) rfl (by norm_num) (n := {N(jb)}) (g := {F(jb)}) (n\' := {N(jt)}) (g\' := {F(jt)}) (N := {MN}) (F := {MF}) (m := {m}) {DEC} {DEC} {DEC} {DEC} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)\n'
            extra=['fU']
        else:
            Lt=f'({x} + Tl t (1 / 2 - off t q)) ({x} + Rr t (1 / 2 - off t q))';Lb=f'({x} + Lr t (-(1 / 2) - off t q)) ({x} + Br t (-(1 / 2) - off t q))'
            if not inn(jt):o+=f'{p}have fR2 : rr ({be} + 2) {Lt} * E ≤ 0 := by rw [rr_out (by norm_num)]; simp\n'
            elif nm=='full-top':o+=f'{p}have fR2 := rTF {base} {rt} {nnf(jt)} (b := {min(N(jt),F(jt))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
            else:o+=f'{p}have fR2 := rTD {base} {rt} {nnf(jt)} (b := {max(N(jt),F(jt))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
            if not inn(jb):o+=f'{p}have fS2 : rr ({be} - 2) {Lb} * E ≤ 0 := by rw [rr_out (by norm_num)]; simp\n'
            elif nm=='full-bottom':o+=f'{p}have fS2 := rBF {base} {rb} {nnf(jb)} (b := {min(N(jb),F(jb))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
            elif nm=='zone':
                if pair:o+=f'{p}have fS2 := rZP t0 t1 hE q0 q1 hd {rb} (g := {F(jb)}) {DEC} {DEC}\n'
                else:o+=f'{p}have fS2 := rZO {base} {rb} (g := {F(jb)}) {DEC} {DEC} (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2])\n'
            else:o+=f'{p}have fS2 := rBD {base} {rb} {nnf(jb)} (b := {max(N(jb),F(jb))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
            extra=['fR2','fS2']
        if pair:
            mx=max(lv(j) for j in V['set']);lo,hi=min(V['set'])+7,max(V['set'])+8
            sg=''
            if box[0][1]<=Q(1,2):sg=f'have : off t q ≤ 0 := by unfold off; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) sg.le'
            elif box[0][0]>=Q(1,2)+T/2:sg=f'have : 0 ≤ off t q := by unfold off; exact div_nonneg (by nlinarith) sg.le'
            if sg:o+=f'{p}{sg}\n'
            o+=f'{p}obtain ⟨l, h, l\', h\', v1, v2, v3, v4⟩ := v_two t0 t1 (y := {y}) hd (i := {lo}) (j := {hi}) (b := {mx}) (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; linarith [ob.1, ob.2]) (by push_cast; linarith [ob.1, ob.2])\n'
            o+=f'{p}have A := near_sum t0 t1 x0 x1 q0 q1 {com} v1 v2 v3\n'
            o+=f'{p}have fV : (vm l h + vm l\' h\') * E ≤ U - U\' + (({mx} : ℕ) : ℝ) * (t * E) := by rw [← gV]; refine (mul_le_mul_of_nonneg_right v4 (E_pos t0 t1 hE).le).trans (le_of_eq (by ring))\n'
        qa,qb=box[0];da,db=box[1]
        ar=f'{names[i]}'+(' (d := 0)' if pair else '')+' t0 t1 hE (by linarith) (by linarith)'
        if not pair:ar+=(' (by nlinarith [hd.1])' if da==Q(-1,2) else ' (by nlinarith)')+(' (by nlinarith [hd.2])' if db==Q(1,2) else ' (by nlinarith)')
        ar+=' '+' '.join(['fR1','fR0','fS1']+extra+[f'fD{j}' for j in gj]+['fV','fT','fB'])
        o+=f'{p}refine finish t0 t1 hE A ?_\n{p}unfold gd\n{p}exact {ar}\n'
        return o
    def rec(tr,ind):
        p=' '*ind
        if tr[0]=='leaf':return leaf(tr[1],ind)
        v='q' if tr[0]=='q' else 'd'
        A=rec(tr[2],ind+2);B=rec(tr[3],ind+2)
        fix=lambda s:p+'· '+s[ind+2:]
        return f'{p}rcases le_total {v} ({num(tr[1])}) with c{ind} | c{ind}\n'+fix(A)+fix(B)
    return txt+rec(tree,2)+'\n'
# mid cases -------------------------------------------------------------------
def midtext(b,pair):
    be=b+7;E_=Z.E;K=Z.K;t=Z.t;si2=Z.si*Z.si
    x='(13 / 4 - δ)' if pair else '(11 / 4 - d)'
    # value = F0 + F1 * (e sigma) + d F2 ;  e E = (e sigma) (1-t^2), e sigma^2 = (e sigma) sigma
    S=sum((Z.B(b+i) for i in(-1,0,1,2)),Q(0))*E_+2*t*t*K*sum(Z.hi(b+i) for i in(-1,0,1,2))
    ar=sum((Z.g(j) for j in range(0,b-1)),Q(0))*E_+t*t*t*K*Z.g(b+2);gs=Q(0)
    for i in(-1,0,1,2):ar=ar+Z.g(b+i)*(Q(1,2)*E_-Q(i,4)*si2);gs+=Z.g(b+i)
    l=Z.l
    if pair:z1=-K+3*t*K;z2=K-3*t*K
    else:z1=2*Z.d*K+t*K;z2=2*Z.d*K-t*K
    cu_=max(0,lv(b+2)-lv(b+1))+max(0,lv(b+3)-lv(b+2));cw=max(0,lv(b-3)-lv(b-2))+max(0,lv(b-2)-lv(b-1))
    V=(Z.LL(b+2)-Z.LL(b-2))*E_+t*z1*l(b+2)-t*z2*l(b-2)+Q(21,10)*t*t*E_*Q(cu_+cw,W)
    st_=list(range(b-2,b+3));mx=max(lv(j) for j in st_)
    if pair:V=V+t*E_*Q(mx,W)
    G=S+ar+V-E_                               # F0 + d F2
    F1=Z.ik*(l(b+2)-l(b-2))+gs*Z.si
    G=P({k:v for k,v in G.items() if v!=0});F1=P({k:v for k,v in F1.items() if v!=0})
    nm0=f"{'mid2' if pair else 'mid1'}_{be}";name='am_'+nm0
    hy=[]
    for n,i in(('R2',2),('R1',1),('R0',0),('S1',-1)):
        j=b+i
        hy.append((f'f{n}',f"{n} * E ≤ ({cN(N(j))} + {cN(F(j))}) / 2 * E + {cN(max(N(j),F(j)))} * (2 * t ^ 2 * {SG})" if 0<=j<12 else f'{n} * E ≤ 0'))
    for j in gj:
        i=j-b;n=f'D{j}'
        s=f'0 ≤ {n} * E' if i<=-2 else f'1 / 2 * E + ({num(Q(i,4))} - e) * {SG} ^ 2 ≤ {n} * E' if i<=1 else f'1 / 2 * E + (1 / 2 - e) * {SG} ^ 2 - t ^ 3 * {SG} ≤ {n} * E' if i==2 else f'E ≤ {n} * E'
        hy.append((f'f{n}',s))
    r=(f'e * E + t * (3 * t - 1) * {SG}',f'e * E - t * (3 * t - 1) * {SG}') if pair else (f'e * E + 2 * d * t * {SG} + t ^ 2 * {SG}',f'e * E + 2 * d * t * {SG} - t ^ 2 * {SG}')
    vv=f"({cN(SL(b+2))} / 4 * E + {cN(lv(b+2))} * ({r[0]}) + 21 / 10 * t ^ 2 * {cN(cu_)} * E) - ({cN(SL(b-2))} / 4 * E + {cN(lv(b-2))} * ({r[1]}) - 21 / 10 * t ^ 2 * {cN(cw)} * E)"
    if pair:vv+=f' + {cN(mx)} * (t * E)'
    hy.append(('fV',f'VV * E ≤ {vv}'))
    s=f'theorem {name} {{t e d E R2 R1 R0 S1 VV D0 D6 D10 D11 D12 : ℝ}} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = {SG} * {PP})\n    (ea : t * (1 - t) ≤ e * {SG}) (eb : e * {SG} ≤ 1 / 4 * {SG} - t * (1 - t))'
    if not pair:s+=f' (da : (-(1 / 2)) * {SG} + t * (1 - t) ≤ d * {SG}) (db : d * {SG} ≤ 1 / 2 * {SG} - t * (1 - t))'
    for n,h in hy:s+=f'\n    ({n} : {h})'
    s+='\n    : (R2 + R1 + R0 + S1 + VV + (10000 - (528 * D0 + 3594 * D6 + 199 * D10 + 4165 * D11 + 1514 * D12))) * E ≤ 10000 * E := by\n  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at *\n'
    box=[(Q(0),Q(0)),(Q(0),Q(0)) if pair else (Q(-1,2),Q(1,2))]
    for n,L in(('A',t*(Z.one-t)),('B',Q(1,4)*Z.si-t*(Z.one-t))):
        f=G+F1*L;f=P({k:v for k,v in f.items() if v!=0})
        body,_=ends(f,box,pair,True)
        s+=f'  have P{n} : {poly(f)} ≤ 0 := {body}\n'
    s+=f'  have C := aff_two (f0 := {poly(G)}) (f1 := {poly(F1)}) (u := e * {SG}) (L := t * (1 - t)) (H := 1 / 4 * {SG} - t * (1 - t)) ea eb (by linarith) (by linarith)\n'
    s+=f'  subst hE\n  linarith\n\n'
    y=f'((({be} : ℕ) : ℝ) / 4 + e)';D='δ' if pair else 'd'
    hyp='(hd : -h0 t ≤ δ ∧ δ ≤ h0 t)' if pair else '(hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t)'
    s+=f'''theorem {nm0} {{t e {D} : ℝ}} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) {hyp} :
    sideM.win.measure 10000 (openSq 1 ({x}, {y}) (co t) (si t)) ≤ 1 := by
  obtain ⟨E, hE⟩ : ∃ E, E = (1 + t ^ 2) * (1 - t ^ 2) := ⟨_, rfl⟩
  have hh : 0 < h0 t ∧ h0 t ≤ t := hh_bd t0 t1
  have hs : h0 t * (1 + t ^ 2) = t * (1 - t) := by unfold h0; field_simp
  have sg : 0 < 1 + t ^ 2 := by positivity
  have hb := hd_bd t0 t1
  have x0 : 2 ≤ {x} := by linarith [hd.1, hd.2]
  have x1 : {x} ≤ 7 / 2 := by linarith [hd.1, hd.2]
'''
    for n,i,u in(('R2',2,'1 / 2'),('R1',1,'1 / 4'),('R0',0,'0'),('S1',-1,'-(1 / 4)')):
        a=f'{be} + {i}' if i>0 else f'{be} - 1' if i==-1 else f'{be}';j=b+i
        L=f'({x} + Lr t ({u} - e)) ({x} + Rr t ({u} - e))'
        if 0<=j<12:s+=f'  have f{n} := rF t0 t1 hE x0 x1 (a := {a}) {j} rfl (by norm_num) (f := {u} - e) (by rw [abs_le]; constructor <;> linarith) {nnf(j)} (b := {max(N(j),F(j))}) {DEC} {DEC} (by norm_num) (by norm_num)\n'
        else:s+=f'  have f{n} : rr ({a}) {L} * E ≤ 0 := by rw [rr_out (by norm_num)]; simp\n'
    for j in gj:
        i=j-b;ex=f'({j+7} / 4 - {y})'
        if i<=-2:s+=f'  have fD{j} : 0 ≤ low (co t) (si t) {ex} * E := mul_nonneg (lZ t0 t1 _) (E_pos t0 t1 hE).le\n'
        elif i<=1:s+=f'  have fD{j} := lM t0 t1 hE (η := {ex}) (v := {num(Q(i,4))} - e) (by push_cast; ring) (by linarith)\n'
        elif i==2:s+=f'  have fD{j} := lM\' t0 t1 hE (η := {ex}) (e := e) (by push_cast; ring) e0 e1\n'
        else:s+=f'  have fD{j} : E ≤ low (co t) (si t) {ex} * E := by rw [lO t0 t1 (by push_cast; linarith), one_mul]\n'
    com=f'(β := {be}) (by norm_num) (by norm_num)'
    lt=(f'(s := {SL(b+2)}) (a := {lv(b+1)}) (b := {lv(b+2)}) (c := {lv(b+3)}) (s\' := {SL(b-2)}) (a\' := {lv(b-3)}) (b\' := {lv(b-2)}) (c\' := {lv(b-1)}) (u := {cu_}) (w := {cw}) '+' '.join([DEC]*8)+' rfl rfl')
    if pair:
        s+=f'  have gV := vM2 t0 t1 hE e0 e1 {com} {lt}\n'
        s+=f'  obtain ⟨l, h, l\', h\', v1, v2, v3, v4⟩ := v_two t0 t1 (y := {y}) hd (i := {be-2}) (j := {be+3}) (b := {mx}) (by norm_num) (by norm_num) (by decide +kernel) (by push_cast; linarith) (by push_cast; linarith)\n'
        s+=f'  have A := mid_sum t0 t1 x0 x1 e0 e1 {com} v1 v2 v3\n'
        s+=f'  have fV := ((mul_le_mul_of_nonneg_right v4 (E_pos t0 t1 hE).le).trans (le_of_eq (add_mul _ _ E))).trans (add_le_add gV (le_of_eq (mul_assoc (({mx} : ℕ) : ℝ) t E)))\n'
    else:
        s+=f'  have fV := vM1 t0 t1 hE e0 e1 hd {com} {lt}\n'
        s+=f'  obtain ⟨v1, v2, v3⟩ := v_one t0 t1 (y := {y}) hd\n'
        s+=f'  have A := mid_sum t0 t1 x0 x1 e0 e1 {com} v1 v2 v3\n'
        s+=f'  have q : vm ({y} + d * ta t - hc t) ({y} + d * ta t + hc t) + vm 0 0 = V1 t {y} d := by unfold vm V1; ring\n  rw [q] at A\n'
    ar=f'{name} t0 t1 hE (by nlinarith) (by nlinarith)'+('' if pair else ' (by nlinarith [hd.1]) (by nlinarith [hd.2])')
    if pair:ar=ar.replace(name,name+' (d := 0)')
    ar+=' '+' '.join(['fR2','fR1','fR0','fS1']+[f'fD{j}' for j in gj]+['fV'])
    s+=f'  refine finish t0 t1 hE A ?_\n  unfold gd\n  exact {ar}\n\n'
    return s
HD='''import SquareCover.Sound.AffTiny8

/-! Generated by `gen/aff/tiny_cases_lean.py`: tiny tilts on a side, centre near height `%s` (window coordinates). -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

'''
if __name__=='__main__':
    for b in range(-3,14):
        s=HD%f'{b+7}/4'
        if b in(10,13):s+='set_option maxHeartbeats 4000000\n\n'
        for pair in(False,True):s+=neartext(b,pair)+midtext(b,pair)
        open(f'{OUT}/AffTinyC{b+7}.lean','w').write(s+'end SquareCover.Sound\n')
        print(b,len(s),flush=True)
