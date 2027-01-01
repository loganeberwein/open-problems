/-
The piecewise refutation checker of `TH.Run`, with the variables renumbered inside each
piece, so that the clause bit masks stay small.

`vars` lists the variables of the piece.  The literal `l` of the piece stands for the literal
`2 * vars[l / 2] + l % 2` of the encoder.  A packed clause is `n + 2^17 * literals`.
-/
import Hypergraph5.NT.Enc

namespace NT

open TH

/-- position of the lists of variables in the table -/
noncomputable def loadVars (d : ℕ) (vars : List ℕ) : ℕ → Tr → Tr :=
  List.rec (motive := fun _ => ℕ → Tr → Tr) (fun _ t => t)
    (fun v _ ih n t => (setF d t n v).force fun t' => fc (Nat.add n 1) fun n' => ih n' t') vars

/-- check that the `n` packed literals in `s` stand for the literals `l` -/
noncomputable def matchL (d : ℕ) (vt : Tr) (l : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun n _ => Nat.beq n 0)
    (fun x _ ih n s =>
      cond (Nat.beq n 0) false <|
        fc (Nat.land s 131071) fun y =>
          cond (Nat.beq x (Nat.add (Nat.mul 2 (getF d vt (Nat.div y 2))) (Nat.mod y 2)))
            (ih (Nat.sub n 1) (Nat.shiftRight s 17)) false) l

noncomputable def mask (s : ℕ) : ℕ := maskF (Nat.land s 131071) (Nat.shiftRight s 17) 0

/-- load clauses given by tags: `tags` and `packed` in parallel -/
noncomputable def loadTags (cs dv d : ℕ) (vt : Tr) (k : ℕ → Tr → Bool) (tags : List ℕ) :
    List ℕ → ℕ → Tr → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Tr → Bool) (fun _ id db => k id db)
    (fun t _ ih ps id db =>
      List.casesOn (motive := fun _ => Bool) ps false fun s ps' =>
        cond (matchL dv vt (gen cs t) (Nat.land s 131071) (Nat.shiftRight s 17))
          (fc (mask s) fun D =>
            fc (Nat.add id 1) fun id' =>
            (setF d db id D).force fun db' => ih ps' id' db')
          false) tags

/-- load the handed-over clauses `ins`, given in encoder literals -/
noncomputable def loadIns (dv d : ℕ) (vt : Tr) (k : ℕ → Tr → Bool) (ins : List (List ℕ)) :
    List ℕ → ℕ → Tr → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Tr → Bool) (fun _ id db => k id db)
    (fun c _ ih ps id db =>
      List.casesOn (motive := fun _ => Bool) ps false fun s ps' =>
        cond (matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17))
          (fc (mask s) fun D =>
            fc (Nat.add id 1) fun id' =>
            (setF d db id D).force fun db' => ih ps' id' db')
          false) ins

noncomputable def checkOuts (dv d : ℕ) (vt db : Tr) (outs : List (List ℕ)) :
    List ℕ → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → Bool) (fun _ _ => true)
    (fun c _ ih ids ps =>
      List.casesOn (motive := fun _ => Bool) ids false fun i ids' =>
      List.casesOn (motive := fun _ => Bool) ps false fun s ps' =>
        cond (matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17))
          (cond (Nat.beq (getF d db i) (mask s)) (ih ids' ps') false)
          false) outs

noncomputable def piece (cs dv d : ℕ) (vars tags ptags : List ℕ) (ins : List (List ℕ))
    (pins steps : List ℕ) (k : Tr → Tr → Bool) : Bool :=
  (loadVars dv vars 0 .leaf).force fun vt =>
    loadTags cs dv d vt
      (loadIns dv d vt (fun id db => runF d (k vt) steps id db) ins pins) tags ptags 1 .leaf

/-- A piece that hands clauses over to the next one. -/
noncomputable def mid (cs dv d : ℕ) (vars tags ptags : List ℕ) (ins : List (List ℕ))
    (pins steps : List ℕ) (outs : List (List ℕ)) (ids pouts : List ℕ) : Bool :=
  piece cs dv d vars tags ptags ins pins steps (fun vt db => checkOuts dv d vt db outs ids pouts)

/-- The piece that derives the empty clause. -/
noncomputable def last (cs dv d : ℕ) (vars tags ptags : List ℕ) (ins : List (List ℕ))
    (pins steps : List ℕ) : Bool :=
  piece cs dv d vars tags ptags ins pins steps (fun _ _ => false)

/-! ### Soundness -/

theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

/-- the assignment to the renumbered variables -/
noncomputable def ren (a : ℕ → Bool) (dv : ℕ) (vt : Tr) (n : ℕ) : Bool := a (getF dv vt n)

theorem litVal_ren (a : ℕ → Bool) (dv : ℕ) (vt : Tr) (y : ℕ) :
    litVal (ren a dv vt) y = litVal a (2 * getF dv vt (y / 2) + y % 2) := by
  have h1 : (2 * getF dv vt (y / 2) + y % 2) % 2 = y % 2 := by omega
  have h2 : (2 * getF dv vt (y / 2) + y % 2) / 2 = getF dv vt (y / 2) := by omega
  unfold litVal
  rw [h1, h2]
  rfl

theorem maskF_mono : ∀ (n s acc i : ℕ), acc.testBit i = true → (maskF n s acc).testBit i = true := by
  intro n
  induction n with
  | zero => intro s acc i h; exact h
  | succ n ih =>
    intro s acc i h
    rw [maskF_succ]
    simp only [fc_eq]
    refine ih _ _ _ ?_
    rw [lor_eq, Nat.testBit_or, h, Bool.true_or]

/-- a matched clause that is satisfiable under `a` has a satisfied mask -/
theorem sat_maskF (a : ℕ → Bool) (dv : ℕ) (vt : Tr) (l : List ℕ) :
    ∀ (n s acc : ℕ), matchL dv vt l n s = true → SatL a l →
      Sat (ren a dv vt) (maskF n s acc) := by
  induction l with
  | nil => intro n s acc _ h; obtain ⟨y, hy, -⟩ := h; exact absurd hy List.not_mem_nil
  | cons x xs ih =>
    intro n s acc hm hs
    change cond (Nat.beq n 0) false (fc (Nat.land s 131071) fun y =>
      cond (Nat.beq x (Nat.add (Nat.mul 2 (getF dv vt (Nat.div y 2))) (Nat.mod y 2)))
        (matchL dv vt xs (Nat.sub n 1) (Nat.shiftRight s 17)) false) = true at hm
    cases n with
    | zero => exact absurd hm Bool.false_ne_true
    | succ n =>
      rw [show Nat.beq (n + 1) 0 = false from rfl, cond_false] at hm
      simp only [fc_eq] at hm
      by_cases he : Nat.beq x (Nat.add (Nat.mul 2 (getF dv vt (Nat.div (Nat.land s 131071) 2)))
          (Nat.mod (Nat.land s 131071) 2)) = true
      swap
      · rw [Bool.not_eq_true] at he
        rw [he] at hm
        exact absurd hm Bool.false_ne_true
      rw [he, cond_true] at hm
      rw [Nat.beq_eq] at he
      rw [maskF_succ]
      simp only [fc_eq]
      obtain ⟨y, hy, hv⟩ := hs
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨Nat.land s 131071, maskF_mono _ _ _ _ ?_, ?_⟩
        · rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]
          right
          rw [shl_eq, Nat.shiftLeft_eq, one_mul]
          exact Nat.testBit_two_pow_self
        · rw [litVal_ren]
          have e : y = 2 * getF dv vt (Nat.land s 131071 / 2) + Nat.land s 131071 % 2 := he
          rw [← e]
          exact hv
      · have := ih n _ (Nat.lor acc (Nat.shiftLeft 1 (Nat.land s 131071))) hm ⟨y, hy, hv⟩
        exact this

theorem good_mask (a : ℕ → Bool) (dv : ℕ) (vt : Tr) {l : List ℕ} {s : ℕ}
    (hm : matchL dv vt l (Nat.land s 131071) (Nat.shiftRight s 17) = true)
    (hl : l = [] ∨ SatL a l) : Good (ren a dv vt) (mask s) := by
  rcases hl with rfl | h
  · refine Or.inl ?_
    change Nat.beq (Nat.land s 131071) 0 = true at hm
    rw [Nat.beq_eq] at hm
    unfold mask
    rw [hm]
    rfl
  · exact Or.inr (sat_maskF a dv vt l _ _ 0 hm h)

theorem loadTags_false {cs : ℕ} (M : Model cs) (dv d : ℕ) (vt : Tr) (k : ℕ → Tr → Bool)
    (hk : ∀ id db, db.All (Good (ren M.a dv vt)) → k id db = true → False) :
    ∀ (tags ps : List ℕ) (id : ℕ) (db : Tr),
      db.All (Good (ren M.a dv vt)) → loadTags cs dv d vt k tags ps id db = true → False := by
  intro tags
  induction tags with
  | nil => intro _ id db; exact hk id db
  | cons t ts ih =>
    intro ps id db hdb h
    cases ps with
    | nil => exact absurd h Bool.false_ne_true
    | cons s ps' =>
      change cond (matchL dv vt (gen cs t) (Nat.land s 131071) (Nat.shiftRight s 17))
        (fc (mask s) fun D => fc (Nat.add id 1) fun id' =>
          (setF d db id D).force fun db' => loadTags cs dv d vt k ts ps' id' db') false = true at h
      by_cases hm : matchL dv vt (gen cs t) (Nat.land s 131071) (Nat.shiftRight s 17) = true
      swap
      · rw [Bool.not_eq_true] at hm
        rw [hm] at h
        exact absurd h Bool.false_ne_true
      rw [hm, cond_true] at h
      simp only [fc_eq, setF_eq, Tr.force_eq] at h
      exact ih _ _ _ (Tr.All.set (Or.inl rfl) _ _ _ _ hdb (good_mask _ _ _ hm (M.good t))) h

theorem loadIns_false (a : ℕ → Bool) (dv d : ℕ) (vt : Tr) (k : ℕ → Tr → Bool)
    (hk : ∀ id db, db.All (Good (ren a dv vt)) → k id db = true → False) :
    ∀ (ins : List (List ℕ)), (∀ c ∈ ins, SatL a c) → ∀ (ps : List ℕ) (id : ℕ) (db : Tr),
      db.All (Good (ren a dv vt)) → loadIns dv d vt k ins ps id db = true → False := by
  intro ins
  induction ins with
  | nil => intro _ _ id db; exact hk id db
  | cons c cs' ih =>
    intro hins ps id db hdb h
    cases ps with
    | nil => exact absurd h Bool.false_ne_true
    | cons s ps' =>
      change cond (matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17))
        (fc (mask s) fun D => fc (Nat.add id 1) fun id' =>
          (setF d db id D).force fun db' => loadIns dv d vt k cs' ps' id' db') false = true at h
      by_cases hm : matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17) = true
      swap
      · rw [Bool.not_eq_true] at hm
        rw [hm] at h
        exact absurd h Bool.false_ne_true
      rw [hm, cond_true] at h
      simp only [fc_eq, setF_eq, Tr.force_eq] at h
      exact ih (fun x hx => hins x (List.mem_cons_of_mem _ hx)) _ _ _
        (Tr.All.set (Or.inl rfl) _ _ _ _ hdb
          (good_mask _ _ _ hm (Or.inr (hins c List.mem_cons_self)))) h

/-- the assignment satisfying the mask satisfies the matched clause -/
theorem sat_of_maskF (a : ℕ → Bool) (dv : ℕ) (vt : Tr) (l : List ℕ) :
    ∀ (n s acc : ℕ), matchL dv vt l n s = true → Sat (ren a dv vt) (maskF n s acc) →
      Sat (ren a dv vt) acc ∨ SatL a l := by
  induction l with
  | nil =>
    intro n s acc hm h
    change Nat.beq n 0 = true at hm
    rw [Nat.beq_eq] at hm
    subst hm
    exact Or.inl h
  | cons x xs ih =>
    intro n s acc hm hs
    change cond (Nat.beq n 0) false (fc (Nat.land s 131071) fun y =>
      cond (Nat.beq x (Nat.add (Nat.mul 2 (getF dv vt (Nat.div y 2))) (Nat.mod y 2)))
        (matchL dv vt xs (Nat.sub n 1) (Nat.shiftRight s 17)) false) = true at hm
    cases n with
    | zero => exact absurd hm Bool.false_ne_true
    | succ n =>
      rw [show Nat.beq (n + 1) 0 = false from rfl, cond_false] at hm
      simp only [fc_eq] at hm
      by_cases he : Nat.beq x (Nat.add (Nat.mul 2 (getF dv vt (Nat.div (Nat.land s 131071) 2)))
          (Nat.mod (Nat.land s 131071) 2)) = true
      swap
      · rw [Bool.not_eq_true] at he
        rw [he] at hm
        exact absurd hm Bool.false_ne_true
      rw [he, cond_true] at hm
      rw [Nat.beq_eq] at he
      rw [maskF_succ] at hs
      simp only [fc_eq] at hs
      rcases ih n _ _ hm hs with ⟨i, hi, hv⟩ | ⟨y, hy, hv⟩
      swap
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hv⟩
      rw [lor_eq, Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact Or.inl ⟨i, hi, hv⟩
      rw [shl_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hi
      rw [← hi, litVal_ren] at hv
      have e : x = 2 * getF dv vt (Nat.land s 131071 / 2) + Nat.land s 131071 % 2 := he
      rw [← e] at hv
      exact Or.inr ⟨x, List.mem_cons_self, hv⟩

theorem checkOuts_sat (a : ℕ → Bool) (dv d : ℕ) (vt db : Tr) (hdb : db.All (Good (ren a dv vt))) :
    ∀ (outs : List (List ℕ)), [] ∉ outs → ∀ (ids ps : List ℕ),
      checkOuts dv d vt db outs ids ps = true → ∀ c ∈ outs, SatL a c := by
  intro outs
  induction outs with
  | nil => intro _ _ _ _ c hc; exact absurd hc List.not_mem_nil
  | cons c cs' ih =>
    intro hne ids ps h
    cases ids with
    | nil => exact absurd h Bool.false_ne_true
    | cons i ids' =>
      cases ps with
      | nil => exact absurd h Bool.false_ne_true
      | cons s ps' =>
        change cond (matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17))
          (cond (Nat.beq (getF d db i) (mask s)) (checkOuts dv d vt db cs' ids' ps') false)
          false = true at h
        by_cases hm : matchL dv vt c (Nat.land s 131071) (Nat.shiftRight s 17) = true
        swap
        · rw [Bool.not_eq_true] at hm
          rw [hm] at h
          exact absurd h Bool.false_ne_true
        rw [hm, cond_true] at h
        by_cases he : Nat.beq (getF d db i) (mask s) = true
        swap
        · rw [Bool.not_eq_true] at he
          rw [he] at h
          exact absurd h Bool.false_ne_true
        rw [he, cond_true] at h
        intro e hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        swap
        · exact ih (fun hh => hne (List.mem_cons_of_mem _ hh)) _ _ h e hmem
        have hg : Good (ren a dv vt) (mask s) := by
          rw [Nat.beq_eq] at he
          rw [← he, getF_eq]
          exact Tr.All.get (Or.inl rfl) _ _ _ hdb
        rcases hg with h0 | hs
        · exfalso
          -- a zero mask means an empty clause, which is excluded
          unfold mask at h0
          cases e with
          | nil => exact hne List.mem_cons_self
          | cons x xs =>
            cases hn : Nat.land s 131071 with
            | zero => rw [hn] at hm; exact Bool.false_ne_true hm
            | succ n =>
              rw [hn, maskF_succ] at h0
              simp only [fc_eq] at h0
              have := maskF_mono n (Nat.shiftRight (Nat.shiftRight s 17) 17)
                (Nat.lor 0 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight s 17) 131071)))
                (Nat.land (Nat.shiftRight s 17) 131071) (by
                  rw [lor_eq, shl_eq, Nat.shiftLeft_eq, one_mul, Nat.testBit_or,
                    Nat.testBit_two_pow_self, Bool.or_true])
              rw [h0, Nat.zero_testBit] at this
              exact Bool.false_ne_true this
        · rcases sat_of_maskF a dv vt e _ _ 0 hm hs with ⟨j, hj, -⟩ | hh
          · rw [Nat.zero_testBit] at hj
            exact absurd hj Bool.false_ne_true
          · exact hh

theorem piece_false {cs : ℕ} (M : Model cs) {dv d : ℕ} {vars tags ptags : List ℕ}
    {ins : List (List ℕ)} {pins steps : List ℕ} {k : Tr → Tr → Bool}
    (h : piece cs dv d vars tags ptags ins pins steps k = true)
    (hins : ∀ c ∈ ins, SatL M.a c)
    (hk : ∀ vt db, db.All (Good (ren M.a dv vt)) → k vt db = true → False) : False := by
  unfold piece at h
  rw [Tr.force_eq] at h
  set vt := loadVars dv vars 0 .leaf
  refine loadTags_false M dv d vt _ (fun id db hdb h' => ?_) tags ptags 1 .leaf trivial h
  refine loadIns_false M.a dv d vt _ (fun id db hdb h'' => ?_) ins hins pins id db hdb h'
  rw [runF_eq] at h''
  exact runK_false _ d (k vt) (hk vt) steps id db hdb h''

theorem mid_false {cs : ℕ} (M : Model cs) {dv d : ℕ} {vars tags ptags : List ℕ}
    {ins : List (List ℕ)} {pins steps : List ℕ} {outs : List (List ℕ)} {ids pouts : List ℕ}
    (h : mid cs dv d vars tags ptags ins pins steps outs ids pouts = true)
    (hne : outs.all (fun c => !c.isEmpty) = true)
    (hins : ∀ c ∈ ins, SatL M.a c) (next : (∀ c ∈ outs, SatL M.a c) → False) : False := by
  refine piece_false M h hins fun vt db hdb hk => next (checkOuts_sat M.a dv d vt db hdb outs ?_ ids pouts hk)
  intro hh
  exact absurd (List.all_eq_true.mp hne [] hh) (by simp)

theorem last_false {cs : ℕ} (M : Model cs) {dv d : ℕ} {vars tags ptags : List ℕ}
    {ins : List (List ℕ)} {pins steps : List ℕ}
    (h : last cs dv d vars tags ptags ins pins steps = true)
    (hins : ∀ c ∈ ins, SatL M.a c) : False :=
  piece_false M h hins fun _ _ _ hk => Bool.false_ne_true hk

end NT
