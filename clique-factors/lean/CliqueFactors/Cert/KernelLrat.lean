/- Kernel-checked LRAT refutations for Lean 4 (core only).
   A clause is a pair of bit masks (p,n): positive and negated variables. Every line of the LRAT file becomes one theorem;
   each hint is one application of `posU`, `negU` or `confl`, whose side condition is a closed `Nat` bit-mask test that the
   kernel evaluates (`Eq.refl true`). No `native_decide`, no `ofReduceBool`. -/
import Lean
namespace KLrat

def Sat (a : Nat → Bool) (p n : Nat) : Prop := ∃ i, (p.testBit i = true ∧ a i = true) ∨ (n.testBit i = true ∧ a i = false)

/-- Partial assignment: variables in `t` are true, variables in `f` are false. -/
def Ok (a : Nat → Bool) (t f : Nat) : Prop := (∀ i, t.testBit i = true → a i = true) ∧ ∀ i, f.testBit i = true → a i = false

inductive F where
  | one (p n : Nat)
  | app (a b : F)

def F.Holds (a : Nat → Bool) : F → Prop
  | .one p n => Sat a p n
  | .app x y => x.Holds a ∧ y.Holds a

def tp (p n t f k t' : Nat) : Bool :=
  and (Nat.beq (Nat.lor (Nat.lor f (Nat.pow 2 k)) p) (Nat.lor f (Nat.pow 2 k))) (and (Nat.beq (Nat.lor t n) t) (Nat.beq (Nat.lor t (Nat.pow 2 k)) t'))
def tn (p n t f k f' : Nat) : Bool :=
  and (Nat.beq (Nat.lor (Nat.lor t (Nat.pow 2 k)) n) (Nat.lor t (Nat.pow 2 k))) (and (Nat.beq (Nat.lor f p) f) (Nat.beq (Nat.lor f (Nat.pow 2 k)) f'))
def tc (p n t f : Nat) : Bool := and (Nat.beq (Nat.lor f p) f) (Nat.beq (Nat.lor t n) t)

theorem sub_of {x y i : Nat} (h : Nat.beq (Nat.lor x y) x = true) (hi : y.testBit i = true) : x.testBit i = true := by
  have h : x ||| y = x := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_or, hi, Bool.or_true]

theorem or_pow {x k i : Nat} (h : (Nat.lor x (Nat.pow 2 k)).testBit i = true) : x.testBit i = true ∨ i = k := by
  have h : (x ||| 2 ^ k).testBit i = true := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
  rcases h with h | h
  · exact .inl h
  · right; simp at h; exact h.symm

theorem posU {a : Nat → Bool} {p n t f : Nat} (k t' : Nat) (c : Sat a p n) (e : tp p n t f k t' = true) (r : ¬ Ok a t' f) : ¬ Ok a t f := by
  intro ok; unfold tp at e
  rw [Bool.and_eq_true, Bool.and_eq_true] at e; obtain ⟨e1, e2, e3⟩ := e
  have hk : a k = true := by
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := c
    · rcases or_pow (sub_of e1 h1) with h | rfl
      · rw [ok.2 i h] at h2; cases h2
      · exact h2
    · rw [ok.1 i (sub_of e2 h1)] at h2; cases h2
  refine r ⟨fun i hi => ?_, ok.2⟩
  rw [← Nat.eq_of_beq_eq_true e3] at hi
  rcases or_pow hi with h | rfl
  · exact ok.1 i h
  · exact hk

theorem negU {a : Nat → Bool} {p n t f : Nat} (k f' : Nat) (c : Sat a p n) (e : tn p n t f k f' = true) (r : ¬ Ok a t f') : ¬ Ok a t f := by
  intro ok; unfold tn at e
  rw [Bool.and_eq_true, Bool.and_eq_true] at e; obtain ⟨e1, e2, e3⟩ := e
  have hk : a k = false := by
    obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := c
    · rw [ok.2 i (sub_of e2 h1)] at h2; cases h2
    · rcases or_pow (sub_of e1 h1) with h | rfl
      · rw [ok.1 i h] at h2; cases h2
      · exact h2
  refine r ⟨ok.1, fun i hi => ?_⟩
  rw [← Nat.eq_of_beq_eq_true e3] at hi
  rcases or_pow hi with h | rfl
  · exact ok.2 i h
  · exact hk

theorem confl {a : Nat → Bool} {p n t f : Nat} (c : Sat a p n) (e : tc p n t f = true) : ¬ Ok a t f := by
  intro ok; unfold tc at e; rw [Bool.and_eq_true] at e
  obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := c
  · rw [ok.2 i (sub_of e.1 h1)] at h2; cases h2
  · rw [ok.1 i (sub_of e.2 h1)] at h2; cases h2

theorem fin {a : Nat → Bool} {p n : Nat} (r : ¬ Ok a n p) : Sat a p n := by
  apply Classical.byContradiction; intro hn
  refine r ⟨fun j hj => ?_, fun j hj => ?_⟩
  · cases e : a j
    · exact absurd ⟨j, .inr ⟨hj, e⟩⟩ hn
    · rfl
  · cases e : a j
    · rfl
    · exact absurd ⟨j, .inl ⟨hj, e⟩⟩ hn

theorem empty {a : Nat → Bool} (h : Sat a 0 0) : False := by obtain ⟨i, h | h⟩ := h <;> simp at h
theorem lft {a x y} (h : (F.app x y).Holds a) : x.Holds a := h.1
theorem rgt {a x y} (h : (F.app x y).Holds a) : y.Holds a := h.2

open Lean Elab Command

def fastAdd (d : Declaration) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 1000000 d none with
  | .ok e => setEnv e
  | .error e => throwError e.toMessageData {}

/-- `lrat_unsat name "f.cnf" "f.lrat"` adds `name.cnf : KLrat.F` and `name : ∀ a, ¬ name.cnf.Holds a`. -/
elab "lrat_unsat " nm:ident c:str l:str : command => liftCoreM do
  let cnf ← IO.FS.lines c.getString
  let prf ← IO.FS.lines l.getString
  let ints (s : String) : Array _root_.Int := (s.splitOn " ").foldl (fun a w => match w.toInt? with | some i => a.push i | none => a) #[]
  let masks (ls : Array _root_.Int) : Nat × Nat := ls.foldl (init := ((0 : Nat), (0 : Nat))) fun (acc : Nat × Nat) (l : _root_.Int) =>
    if l > 0 then (acc.1 ||| (1 <<< _root_.Int.toNat l), acc.2) else (acc.1, acc.2 ||| (1 <<< _root_.Int.toNat (-l)))
  let N := mkRawNatLit
  let base := (← getCurrNamespace) ++ nm.getId
  let aT := mkForall `i .default (mkConst ``Nat) (mkConst ``Bool)
  let sat (a : Expr) (c : Nat × Nat) := mkApp3 (mkConst ``Sat) a (N c.1) (N c.2)
  let mut cls : Array (Nat × Nat) := #[(0, 0)]
  let mut prs : Array Expr := #[default]          -- proofs of the clauses, as terms in `a` (bvar 1) and `h` (bvar 0)
  for s in cnf.toList.drop 1 do cls := cls.push (masks (ints s).pop)
  let m := cls.size - 1
  -- balanced conjunction
  let cc := mkConst (base ++ `cnf)
  let rec go (fuel lo hi : Nat) : Expr := match fuel with
    | 0 => default
    | fuel + 1 => if hi ≤ lo + 1 then mkApp2 (mkConst ``F.one) (N cls[lo]!.1) (N cls[lo]!.2) else
      let mid := (lo + hi) / 2; mkApp2 (mkConst ``F.app) (go fuel lo mid) (go fuel mid hi)
  fastAdd <| .defnDecl { name := base ++ `cnf, levelParams := [], type := mkConst ``F, value := go 64 1 (m + 1), hints := .abbrev, safety := .safe }
  let ctx (b : Expr) (lam : Bool) := if lam then .lam `a aT (.lam `h (mkApp2 (mkConst ``F.Holds) (.bvar 0) cc) b .default) .default
    else Expr.forallE `a aT (.forallE `h (mkApp2 (mkConst ``F.Holds) (.bvar 0) cc) b .default) .default
  let mut stk : List (Nat × Nat × Expr × Expr) := [(1, m + 1, go 64 1 (m + 1), .bvar 0)]
  let mut out : Array Expr := #[]
  while true do
    match stk with
    | [] => break
    | (lo, hi, e, pf) :: r =>
      if hi ≤ lo + 1 then out := out.push pf; stk := r
      else
        let mid := (lo + hi) / 2
        let x := e.appFn!.appArg!; let y := e.appArg!
        stk := (lo, mid, x, mkApp4 (mkConst ``lft) (.bvar 1) x y pf) :: (mid, hi, y, mkApp4 (mkConst ``rgt) (.bvar 1) x y pf) :: r
  let mut i := 1
  for pf in out do
    let nme := .num base i
    fastAdd <| .thmDecl { name := nme, levelParams := [], type := ctx (sat (.bvar 1) cls[i]!) false, value := ctx pf true }
    prs := prs.push (mkApp2 (mkConst nme) (.bvar 1) (.bvar 0)); i := i + 1
  let rfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let A := Expr.bvar 1
  -- literals and partial applications are shared, which keeps the terms (and the `.olean`) small
  let pA := mkApp (mkConst ``posU) A; let nA := mkApp (mkConst ``negU) A; let cA := mkApp (mkConst ``confl) A
  let ks := (Array.range 1024).map N
  let mut lits : Array (Expr × Expr) := cls.map fun c => (N c.1, N c.2)
  for s in prf do
    if (s.splitOn " ")[1]! == "d" then continue
    let ws := ints s
    let z := (ws.toList.drop 1).findIdx (· == 0) + 1
    let (p, n) := masks (ws.extract 1 z)
    let hs := (ws.extract (z + 1) (ws.size - 1)).map _root_.Int.toNat
    let pE := N p; let nE := N n
    let mut t := n; let mut f := p; let mut tE := nE; let mut fE := pE
    let mut acc : Array Expr := #[]
    let mut last : Expr := default
    for h in hs do
      let (cp, cn) := cls[h]!; let (cpE, cnE) := lits[h]!
      let u := cp ^^^ (cp &&& f); let v := cn ^^^ (cn &&& t)
      if u == 0 && v == 0 then last := mkApp2 (mkApp4 cA cpE cnE tE fE) prs[h]! rfl'; break
      else if v == 0 then
        t := t ||| u; let t' := N t
        acc := acc.push (mkApp4 (mkApp4 pA cpE cnE tE fE) ks[u.log2]! t' prs[h]! rfl'); tE := t'
      else
        f := f ||| v; let f' := N f
        acc := acc.push (mkApp4 (mkApp4 nA cpE cnE tE fE) ks[v.log2]! f' prs[h]! rfl'); fE := f'
    let body := mkApp4 (mkConst ``fin) A pE nE (acc.foldr (fun g e => mkApp g e) last)
    let nme := .num base i
    fastAdd <| .thmDecl { name := nme, levelParams := [], type := ctx (mkApp3 (mkConst ``Sat) A pE nE) false, value := ctx body true }
    cls := cls.push (p, n); lits := lits.push (pE, nE); prs := prs.push (mkApp2 (mkConst nme) (.bvar 1) (.bvar 0)); i := i + 1
  let ty := Expr.forallE `a aT (mkApp (mkConst ``Not) (mkApp2 (mkConst ``F.Holds) (.bvar 0) cc)) .default
  fastAdd <| .thmDecl { name := base, levelParams := [], type := ty, value := ctx (mkApp2 (mkConst ``empty) (.bvar 1) prs.back!) true }
end KLrat
