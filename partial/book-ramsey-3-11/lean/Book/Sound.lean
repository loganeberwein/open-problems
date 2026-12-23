/- Soundness of the encoding: a suitably labelled graph satisfies `formula D`. -/
import Book.Encoding

open Std.Sat

namespace Book

def litVal (a : Nat → Bool) (l : Lit) : Bool := a l.1 == l.2
def gateVal (a : Nat → Bool) (g : Gate) : Bool := g.any fun P => P.all (litVal a)
def Holds (a : Nat → Bool) (C : List Lit) : Prop := C.any (litVal a) = true

/-- The variables from `s` on take the values of the gates `gs`. -/
def GatesAt (a : Nat → Bool) : Nat → List Gate → Prop
  | _, [] => True
  | s, g :: gs => a s = gateVal a g ∧ GatesAt a (s + 1) gs

theorem gatesAt_append {a s g1 g2} :
    GatesAt a s (g1 ++ g2) ↔ GatesAt a s g1 ∧ GatesAt a (s + g1.length) g2 := by
  induction g1 generalizing s with
  | nil => simp [GatesAt]
  | cons g gs ih =>
    have e : s + 1 + gs.length = s + (gs.length + 1) := by omega
    simp only [List.cons_append, GatesAt, ih, List.length_cons, e, and_assoc]

theorem gatesAt_get {a s gs} (h : GatesAt a s gs) (k : Nat) (hk : k < gs.length) :
    a (s + k) = gateVal a gs[k] := by
  induction gs generalizing s k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have e : s + (k + 1) = s + 1 + k := by omega
      rw [e]
      simpa using ih h.2 k (by simpa using hk)

/-! ### Satisfying the gates -/

theorem litVal_not (a : Nat → Bool) (l : Lit) : litVal a (l.1, !l.2) = !litVal a l := by
  unfold litVal
  cases a l.1 <;> cases l.2 <;> rfl

theorem gateClauses_sound {a s gs} (h : GatesAt a s gs) :
    ∀ C ∈ gateClauses s gs, Holds a C := by
  induction gs generalizing s with
  | nil => simp [gateClauses]
  | cons g gs ih =>
    intro C hC
    simp only [gateClauses, List.mem_append, List.mem_map] at hC
    rcases hC with ⟨P, hP, rfl⟩ | hC
    · unfold Holds
      rw [List.any_eq_true]
      cases hall : P.all (litVal a) with
      | true =>
        have hs : a s = true := by
          rw [h.1]
          exact List.any_eq_true.2 ⟨P, hP, hall⟩
        exact ⟨(s, true), by simp, by simp [litVal, hs]⟩
      | false =>
        obtain ⟨l, hl, hf⟩ := List.all_eq_false.1 hall
        refine ⟨(l.1, !l.2), List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩), ?_⟩
        rw [litVal_not]
        simpa using hf
    · exact ih h.2 C hC

def extend (a : Nat → Bool) : Nat → List Gate → (Nat → Bool)
  | _, [] => a
  | s, g :: gs => extend (fun n => if n = s then gateVal a g else a n) (s + 1) gs

theorem extend_below (a : Nat → Bool) (s gs n) (h : n < s) : extend a s gs n = a n := by
  induction gs generalizing a s with
  | nil => rfl
  | cons g gs ih =>
    rw [extend, ih _ _ (by omega)]
    simp [show n ≠ s by omega]

theorem gateVal_congr {a b : Nat → Bool} {g : Gate} {s : Nat}
    (hg : (g.all fun P => P.all fun l => decide (l.1 < s)) = true)
    (h : ∀ n, n < s → a n = b n) : gateVal a g = gateVal b g := by
  unfold gateVal
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at *
  have key : ∀ P ∈ g, ∀ l ∈ P, litVal a l = litVal b l := fun P hP l hl => by
    unfold litVal
    rw [h _ (hg P hP l hl)]
  constructor
  · rintro ⟨P, hP, hall⟩
    exact ⟨P, hP, fun l hl => by rw [← key P hP l hl]; exact hall l hl⟩
  · rintro ⟨P, hP, hall⟩
    exact ⟨P, hP, fun l hl => by rw [key P hP l hl]; exact hall l hl⟩

theorem gatesAt_extend (a : Nat → Bool) (s gs) (h : wfGates s gs = true) :
    GatesAt (extend a s gs) s gs := by
  induction gs generalizing a s with
  | nil => trivial
  | cons g gs ih =>
    rw [wfGates, Bool.and_eq_true] at h
    refine ⟨?_, ih _ _ h.2⟩
    rw [extend, extend_below _ _ _ _ (by omega)]
    simp only [↓reduceIte]
    apply gateVal_congr h.1
    intro n hn
    rw [extend_below _ _ _ _ (by omega)]
    simp [show n ≠ s by omega]

theorem run_sound {a s} {fs : List (Nat → Block)}
    (h : GatesAt a s (run s fs).gates)
    (hf : ∀ f ∈ fs, ∀ s', GatesAt a s' (f s').gates → ∀ C ∈ (f s').asserts, Holds a C) :
    ∀ C ∈ (run s fs).asserts, Holds a C := by
  induction fs generalizing s with
  | nil => simp [run]
  | cons f fs ih =>
    rw [run] at h
    simp only [gatesAt_append] at h
    intro C hC
    rw [run] at hC
    simp only [List.mem_append] at hC
    rcases hC with hC | hC
    · exact hf f (by simp) s h.1 C hC
    · exact ih h.2 (fun f' hf' => hf f' (by simp [hf'])) C hC

theorem cnf_sat {a : Nat → Bool} {b : Block} (hg : GatesAt a base b.gates)
    (ha : ∀ C ∈ b.asserts, Holds a C) : (cnfOf b).eval a = true := by
  unfold cnfOf CNF.eval
  simp only [List.all_toArray, List.all_eq_true, List.mem_map]
  rintro c ⟨C, hC, rfl⟩
  unfold CNF.Clause.eval
  rw [CNF.Clause.literals_ofLiterals]
  rcases List.mem_append.1 hC with hC | hC
  · exact gateClauses_sound hg C hC
  · exact ha C hC

/-! ### Counter -/

theorem layer_sound {a s l cap start c} (h : GatesAt a start (layer s l cap))
    (hs : ∀ k v, s[k]? = some v → a v = true → k + 1 ≤ c) :
    ∀ k v, (List.range' start (layer s l cap).length)[k]? = some v → a v = true →
      k + 1 ≤ c + (if litVal a l then 1 else 0) := by
  intro k v hv ha
  obtain ⟨hk, hkv⟩ := List.getElem?_eq_some_iff.1 hv
  rw [List.length_range'] at hk
  rw [List.getElem_range'] at hkv
  have e : v = start + k := by omega
  rw [e, gatesAt_get h k hk] at ha
  unfold gateVal at ha
  obtain ⟨P, hP, hall⟩ := List.any_eq_true.1 ha
  simp only [layer, List.getElem_map, List.getElem_range, List.mem_append] at hP
  rcases hP with hP | hP
  · split at hP
    · rename_i w hw
      simp only [List.mem_singleton] at hP
      subst hP
      simp [litVal] at hall
      have := hs k w hw hall
      omega
    · simp at hP
  · split at hP
    · simp only [List.mem_singleton] at hP
      subst hP
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hall
      simp only [hall, ↓reduceIte]
      omega
    · split at hP
      · rename_i w hw
        simp only [List.mem_singleton] at hP
        subst hP
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
        have hw1 : a w = true := by simpa [litVal] using hall.2
        have := hs (k - 1) w hw hw1
        simp only [hall.1, ↓reduceIte]
        omega
      · simp at hP

theorem counter_sound {a cap start ls s c}
    (h : GatesAt a start (counter cap start ls s).1)
    (hs : ∀ k v, s[k]? = some v → a v = true → k + 1 ≤ c) :
    ∀ k v, (counter cap start ls s).2[k]? = some v → a v = true →
      k + 1 ≤ c + ls.countP (litVal a) := by
  induction ls generalizing start s c with
  | nil => simpa [counter] using hs
  | cons l ls ih =>
    rw [counter] at h
    simp only [gatesAt_append] at h
    intro k v hv ha
    rw [counter] at hv
    have := ih h.2 (layer_sound h.1 hs) k v hv ha
    rw [List.countP_cons]
    omega

theorem atMost_sound {a start cap lits guard}
    (h : GatesAt a start (atMost start cap lits guard).gates)
    (hc : ¬ Holds a guard → lits.countP (litVal a) ≤ cap) :
    ∀ C ∈ (atMost start cap lits guard).asserts, Holds a C := by
  intro C hC
  unfold atMost at h hC
  simp only at h hC
  split at hC
  · rename_i v hv
    simp only [List.mem_singleton] at hC
    subst hC
    unfold Holds at *
    rw [List.any_append, Bool.or_eq_true]
    by_cases hg : guard.any (litVal a) = true
    · exact Or.inl hg
    · refine Or.inr ?_
      cases hav : a v with
      | false => simp [litVal, hav]
      | true =>
        have := counter_sound (c := 0) h (by simp) cap v hv hav
        have := hc hg
        omega
  · simp at hC

/-! ### Pages -/

theorem count_gates {a s} (ws : List Nat) (g : Nat → Gate) (h : GatesAt a s (ws.map g)) :
    ((List.range' s ws.length).map fun p => ((p, true) : Lit)).countP (litVal a)
      = ws.countP fun w => gateVal a (g w) := by
  induction ws generalizing s with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, GatesAt] at h
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.countP_cons, ih h.2]
    simp [litVal, h.1]

theorem pageBlock_sound {a c cap u v start}
    (h : GatesAt a start (pageBlock c cap u v start).gates)
    (hc : a (evar u v) = c →
      (others u v).countP (fun w => (a (evar u w) == c) && (a (evar v w) == c)) ≤ cap) :
    ∀ C ∈ (pageBlock c cap u v start).asserts, Holds a C := by
  unfold pageBlock at h ⊢
  simp only [gatesAt_append] at h ⊢
  apply atMost_sound h.2
  intro hg
  rw [List.length_map, count_gates _ _ h.1]
  have huv : a (evar u v) = c := by
    simp [Holds, litVal] at hg
    exact hg
  have e : (fun w => gateVal a [[(evar u w, c), (evar v w, c)]])
      = fun w => (a (evar u w) == c) && (a (evar v w) == c) := by
    funext w
    simp [gateVal, litVal]
  rw [e]
  exact hc huv

/-! ### Lexicographic constraints -/

/-- "The first components are lexicographically at least the second ones." -/
def geq : List (Bool × Bool) → Bool
  | [] => true
  | (x, y) :: r => if x == y then geq r else x

theorem lexChain_sound {a start prev ps}
    (h : GatesAt a start (lexChain start prev ps).gates)
    (hp : a prev = true → geq (ps.map fun p => (a p.1, a p.2)) = true) :
    ∀ C ∈ (lexChain start prev ps).asserts, Holds a C := by
  induction ps generalizing start prev with
  | nil => simp [lexChain]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [lexChain] at h
    simp only [GatesAt] at h
    intro C hC
    rw [lexChain] at hC
    simp only [List.mem_cons] at hC
    rcases hC with rfl | hC
    · unfold Holds
      cases hprev : a prev with
      | false => simp [litVal, hprev]
      | true =>
        have := hp hprev
        simp only [List.map_cons, geq] at this
        cases hx : a x <;> cases hy : a y <;> simp_all [litVal]
    · refine ih h.2 ?_ C hC
      intro hnew
      rw [h.1] at hnew
      simp [gateVal, litVal] at hnew
      have hprev : a prev = true := by
        rcases hnew with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
      have hxy : a x = a y := by
        rcases hnew with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> rw [h1, h2]
      have := hp hprev
      simpa [geq, hxy] using this

/-! ### The whole formula -/

/-- What the formula with maximum degree `D` asks of a graph `H` on `0..27`. -/
structure Root (H : Nat → Nat → Bool) (D : Nat) : Prop where
  symm : ∀ u v, H u v = H v u
  root : ∀ v, v < 28 → v ≠ 0 → H 0 v = decide (v ≤ D)
  deg : ∀ v, v < 28 → (others v v).countP (H v) ≤ D
  page : ∀ u v, u < v → v < 28 → ∀ c : Bool, H u v = c →
    (others u v).countP (fun w => (H u w == c) && (H v w == c)) ≤ (if c then 2 else 10)
  lex : ∀ p ∈ swaps D, geq ((movedPairs p.1 p.2).map fun q =>
    (H q.1 q.2, H (swap p.1 p.2 q.1) (swap p.1 p.2 q.2))) = true

theorem mem_others {u v w} (h : w ∈ others u v) : w < 28 := by
  simp only [others, List.mem_filter, List.mem_range] at h
  exact h.1

theorem mem_allPairs {p : Nat × Nat} (h : p ∈ allPairs) : p.1 < p.2 ∧ p.2 < 28 := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨u, _, v, ⟨hv, huv⟩, rfl⟩ := h
  exact ⟨huv, hv⟩

theorem mem_swaps {D} (hD : D ≤ 27) {p : Nat × Nat} (h : p ∈ swaps D) :
    1 ≤ p.1 ∧ p.1 < 28 ∧ p.2 < 28 ∧ 1 ≤ p.2 ∧ (decide (p.1 ≤ D) = decide (p.2 ≤ D)) := by
  simp only [swaps, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, _, i, ⟨hi, h1, h2⟩, rfl⟩ := h
  refine ⟨h1, hi, ?_, ?_, ?_⟩ <;> simp only
  · omega
  · omega
  · rw [decide_eq_decide]
    omega

def baseA (H : Nat → Nat → Bool) (n : Nat) : Bool := H (n / 28) (n % 28)

theorem evar_lt {u v} (hu : u < 28) (hv : v < 28) : evar u v < base := by
  unfold evar base
  split <;> omega

theorem baseA_evar {H} (hs : ∀ u v, H u v = H v u) {u v} (hu : u < 28) (hv : v < 28) :
    baseA H (evar u v) = H u v := by
  unfold baseA evar
  split
  · rw [show (u * 28 + v) / 28 = u by omega, show (u * 28 + v) % 28 = v by omega]
  · rw [show (v * 28 + u) / 28 = v by omega, show (v * 28 + u) % 28 = u by omega, hs]

theorem swap_lt {i j x} (hi : i < 28) (hj : j < 28) (hx : x < 28) : swap i j x < 28 := by
  unfold swap
  split
  · exact hj
  · split <;> assumption

theorem refute {H D} (hD : D ≤ 27) (R : Root H D)
    (hwf : wfGates base (run base (blocks D)).gates = true)
    (hu : (formula D).Unsat) : False := by
  let a := extend (baseA H) base (run base (blocks D)).gates
  have hg : GatesAt a base (run base (blocks D)).gates := gatesAt_extend _ _ _ hwf
  have he : ∀ u v, u < 28 → v < 28 → a (evar u v) = H u v := fun u v hu hv => by
    show extend _ _ _ _ = _
    rw [extend_below _ _ _ _ (evar_lt hu hv), baseA_evar R.symm hu hv]
  suffices hA : ∀ C ∈ (run base (blocks D)).asserts, Holds a C by
    have h1 := cnf_sat hg hA
    have h2 := hu a
    unfold formula at h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  apply run_sound hg
  intro f hf s hs C hC
  simp only [blocks, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.not_mem_nil, or_false] at hf
  rcases hf with ((rfl | ⟨v, hv, rfl⟩) | ⟨p, hp, rfl | rfl⟩) | ⟨p, hp, rfl⟩
  · -- vertex 0
    simp only [rootBlock, List.mem_map] at hC
    obtain ⟨v, hv, rfl⟩ := hC
    have h0 : v ≠ 0 := by
      simp [others] at hv
      exact hv.2
    have hv28 := mem_others hv
    simp [Holds, litVal, he 0 v (by omega) hv28, R.root v hv28 h0]
  · -- degrees
    have hv28 := mem_others hv
    refine atMost_sound hs (fun _ => ?_) C hC
    rw [List.countP_map]
    refine Nat.le_trans (Nat.le_of_eq (List.countP_congr fun w hw => ?_)) (R.deg v hv28)
    simp [litVal, he v w hv28 (mem_others hw)]
  all_goals try
    -- pages
    have hp' := mem_allPairs hp
    refine pageBlock_sound hs (fun hc => ?_) C hC
    have h1 : p.1 < 28 := by omega
    rw [he _ _ h1 hp'.2] at hc
    refine Nat.le_trans (Nat.le_of_eq (List.countP_congr fun w hw => ?_))
      (R.page p.1 p.2 hp'.1 hp'.2 _ hc)
    rw [he _ _ h1 (mem_others hw), he _ _ hp'.2 (mem_others hw)]
  · -- symmetry breaking
    have hp' := mem_swaps hD hp
    unfold lexBlock at hs hC
    simp only [GatesAt] at hs hC
    refine lexChain_sound hs.2 (fun _ => ?_) C hC
    rw [List.map_map]
    refine Eq.trans (congrArg geq (List.map_congr_left fun q hq => ?_)) (R.lex p hp)
    have hq' := mem_allPairs (List.mem_filter.1 hq).1
    have h1 : q.1 < 28 := by omega
    simp only [Function.comp]
    rw [he _ _ h1 hq'.2, he _ _ (swap_lt hp'.2.1 hp'.2.2.1 h1) (swap_lt hp'.2.1 hp'.2.2.1 hq'.2)]

end Book
