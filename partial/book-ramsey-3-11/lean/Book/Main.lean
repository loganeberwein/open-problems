/- Relabelling a colouring of K₂₈ so that it satisfies `Root`, and the final theorem. -/
import Book.Certs
import Book.Lower

namespace Book

def Perm (f : Nat → Nat) : Prop := ((List.range 28).map f).Perm (List.range 28)

theorem Perm.lt {f} (hf : Perm f) {u} (hu : u < 28) : f u < 28 :=
  List.mem_range.1 (hf.mem_iff.1 (List.mem_map.2 ⟨u, List.mem_range.2 hu, rfl⟩))

theorem Perm.inj {f} (hf : Perm f) {u v} (hu : u < 28) (hv : v < 28) (h : f u = f v) : u = v := by
  have hn : ((List.range 28).map f).Nodup := hf.nodup_iff.2 List.nodup_range
  have hu' : u < ((List.range 28).map f).length := by simpa
  have hv' : v < ((List.range 28).map f).length := by simpa
  exact (List.Nodup.getElem_inj hn (hi := hu') (hj := hv')).1 (by simpa using h)

theorem Perm.comp {f g} (hf : Perm f) (hg : Perm g) : Perm (f ∘ g) := by
  unfold Perm
  rw [← List.map_map]
  exact (hg.map f).trans hf

theorem count_others {f} (hf : Perm f) (q : Nat → Bool) {u v} (hu : u < 28) (hv : v < 28) :
    (others u v).countP (fun w => q (f w)) = (others (f u) (f v)).countP q := by
  unfold others
  rw [List.countP_filter, List.countP_filter]
  conv => rhs; rw [← hf.countP_eq, List.countP_map]
  refine List.countP_congr fun w hw => ?_
  have hw' := List.mem_range.1 hw
  have key : ∀ x, x < 28 → (f w != f x) = (w != x) := fun x hx => by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq]
    exact ⟨fun h e => h (e ▸ rfl), fun h e => h (hf.inj hw' hx e)⟩
  simp only [Function.comp, key u hu, key v hv]

/-! ### The colouring on natural numbers -/

/-- What we know about a colouring of `K₂₈` without either book. -/
structure Free (A : Nat → Nat → Bool) : Prop where
  symm : ∀ u v, A u v = A v u
  page : ∀ u v, u < 28 → v < 28 → u ≠ v → ∀ c : Bool, A u v = c →
    (others u v).countP (fun w => (A u w == c) && (A v w == c)) ≤ (if c then 2 else 10)

def deg (A : Nat → Nat → Bool) (v : Nat) : Nat := (others v v).countP (A v)

def relabel (A : Nat → Nat → Bool) (f : Nat → Nat) (u v : Nat) : Bool :=
  if u < 28 ∧ v < 28 then A (f u) (f v) else false

/-- `f` puts a vertex of maximum degree `D` first, followed by its neighbourhood. -/
structure Rooted (A : Nat → Nat → Bool) (D : Nat) (f : Nat → Nat) : Prop where
  perm : Perm f
  max : ∀ v, v < 28 → deg A v ≤ D
  root : ∀ v, v < 28 → v ≠ 0 → A (f 0) (f v) = decide (v ≤ D)

def bits : List Bool → Nat
  | [] => 0
  | b :: r => (if b then 2 ^ r.length else 0) + bits r

theorem bits_lt (l : List Bool) : bits l < 2 ^ l.length := by
  induction l with
  | nil => simp [bits]
  | cons b r ih =>
    simp only [bits, List.length_cons, Nat.pow_succ]
    split <;> omega

theorem geq_of_bits (ps : List (Bool × Bool))
    (h : bits (ps.map Prod.snd) ≤ bits (ps.map Prod.fst)) : geq ps = true := by
  induction ps with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨x, y⟩ := p
    have h1 := bits_lt (r.map Prod.fst)
    have h2 := bits_lt (r.map Prod.snd)
    simp only [List.map_cons, bits, List.length_map] at h h1 h2
    cases x <;> cases y <;> simp [geq] at h ⊢
    · exact ih h
    · omega
    · exact ih h

theorem geq_filter {α} (l : List α) (q : α → Bool) (g : α → Bool × Bool)
    (h : ∀ p ∈ l, q p = false → (g p).1 = (g p).2) :
    geq ((l.filter q).map g) = geq (l.map g) := by
  induction l with
  | nil => rfl
  | cons p r ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hq : q p with
    | true =>
      simp only [List.filter_cons, hq, ↓reduceIte, List.map_cons, geq, ih']
    | false =>
      have e := h p (by simp) hq
      rw [List.filter_cons]
      simp only [hq, Bool.false_eq_true, ↓reduceIte, List.map_cons, geq, ih', e, beq_self_eq_true]

theorem exists_max (P : Nat → Prop) (b : Nat) (h : ∃ n, n < b ∧ P n) :
    ∃ n, n < b ∧ P n ∧ ∀ m, m < b → P m → m ≤ n := by
  induction b with
  | zero => obtain ⟨n, hn, _⟩ := h; omega
  | succ b ih =>
    by_cases hb : P b
    · exact ⟨b, by omega, hb, fun m hm _ => by omega⟩
    · have : ∃ n, n < b ∧ P n := by
        obtain ⟨n, hn, hp⟩ := h
        have : n ≠ b := fun e => hb (e ▸ hp)
        exact ⟨n, by omega, hp⟩
      obtain ⟨n, hn, hp, hmax⟩ := ih this
      refine ⟨n, by omega, hp, fun m hm hpm => hmax m ?_ hpm⟩
      have : m ≠ b := fun e => hb (e ▸ hpm)
      omega

theorem exists_rooted (A : Nat → Nat → Bool) : ∃ D f, D ≤ 27 ∧ Rooted A D f := by
  -- a vertex of maximum degree
  have hdeg : ∀ v, v < 28 → deg A v ≤ 27 := fun v hv => by
    have : (others v v).length = 27 := by
      have : ∀ v ∈ List.range 28, (others v v).length = 27 := by decide
      exact this v (List.mem_range.2 hv)
    exact this ▸ List.countP_le_length
  obtain ⟨D, hD, ⟨m, hm, hmD⟩, hmax⟩ :=
    exists_max (fun d => ∃ v, v < 28 ∧ deg A v = d) 28
      ⟨deg A 0, by have := hdeg 0 (by omega); omega, 0, by omega, rfl⟩
  have hall : ∀ v, v < 28 → deg A v ≤ D := fun v hv =>
    hmax _ (by have := hdeg v hv; omega) ⟨v, hv, rfl⟩
  -- list the vertices: `m`, its neighbours, the rest
  let N := (others m m).filter (A m)
  let M := (others m m).filter fun w => !A m w
  let L := m :: (N ++ M)
  have hothers : others m m = (List.range 28).erase m := by
    rw [List.Nodup.erase_eq_filter List.nodup_range]
    unfold others
    simp
  have hL : L.Perm (List.range 28) := by
    refine List.Perm.trans (List.Perm.cons m (List.filter_append_perm (A m) (others m m))) ?_
    rw [hothers]
    exact (List.perm_cons_erase (List.mem_range.2 hm)).symm
  have hlen : L.length = 28 := by simpa using hL.length_eq
  have hN : N.length = D := by
    rw [← hmD]
    exact List.countP_eq_length_filter.symm
  refine ⟨D, fun i => L.getD i 0, by omega, ⟨?_, hall, ?_⟩⟩
  · unfold Perm
    have : (List.range 28).map (fun i => L.getD i 0) = L := by
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rw [this]
    exact hL
  · intro v hv hv0
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    have h0 : L.getD 0 0 = m := rfl
    have hk : L.getD (k + 1) 0 = (N ++ M).getD k 0 := by simp [L, List.getD_eq_getElem?_getD]
    simp only [h0, hk]
    have hNM : (N ++ M).length = 27 := by simpa [L] using hlen
    have hk' : k < (N ++ M).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some,
      List.getElem_append]
    split
    · rename_i h
      have := (List.mem_filter.1 (List.getElem_mem h)).2
      rw [this]
      exact (decide_eq_true (by omega : k + 1 ≤ D)).symm
    · rename_i h
      have := (List.mem_filter.1 (List.getElem_mem (l := M) (n := k - N.length)
        (by rw [List.length_append] at hk'; omega))).2
      rw [Bool.not_eq_true'] at this
      rw [this]
      exact (decide_eq_false (by omega : ¬ k + 1 ≤ D)).symm

theorem relabel_eq {A f u v} (hu : u < 28) (hv : v < 28) : relabel A f u v = A (f u) (f v) := by
  simp [relabel, hu, hv]

theorem perm_swap {i j} (hi : i < 28) (hj : j < 28) : Perm (swap i j) := by
  have inv : ∀ x, swap i j (swap i j x) = x := fun x => by
    unfold swap
    repeat' split
    all_goals omega
  have inj : ∀ x y, swap i j x = swap i j y → x = y := fun x y h => by
    have := congrArg (swap i j) h
    rwa [inv, inv] at this
  have hn : ((List.range 28).map (swap i j)).Nodup :=
    List.pairwise_map.2 (List.nodup_range.imp fun h e => h (inj _ _ e))
  refine (List.perm_ext_iff_of_nodup hn List.nodup_range).2 fun x => ?_
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact swap_lt hi hj hy
  · exact fun hx => ⟨swap i j x, swap_lt hi hj hx, inv x⟩

theorem evar_inj {a b c d : Nat} (ha : a < 28) (hb : b < 28) (hc : c < 28) (hd : d < 28)
    (h : evar a b = evar c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold evar at h
  split at h <;> split at h <;> omega

/-- A colouring without either book can be labelled to satisfy every constraint. -/
theorem exists_root {A} (hA : Free A) : ∃ D f, D ≤ 27 ∧ Root (relabel A f) D := by
  obtain ⟨D, f0, hD, h0⟩ := exists_rooted A
  -- among all rooted labellings take one with the lexicographically largest edge vector
  let code (f : Nat → Nat) := bits (allPairs.map fun p => relabel A f p.1 p.2)
  have hbound : ∀ f, code f < 2 ^ allPairs.length := fun f => by
    have := bits_lt (allPairs.map fun p => relabel A f p.1 p.2)
    rwa [List.length_map] at this
  obtain ⟨n, _, ⟨f, hf, rfl⟩, hmax⟩ :=
    exists_max (fun n => ∃ f, Rooted A D f ∧ code f = n) (2 ^ allPairs.length)
      ⟨code f0, hbound f0, f0, h0, rfl⟩
  have hsymm : ∀ u v, relabel A f u v = relabel A f v u := fun u v => by
    unfold relabel
    by_cases h : u < 28 ∧ v < 28
    · rw [ite_eq_left h, ite_eq_left h.symm, hA.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  have hroot : ∀ v, v < 28 → v ≠ 0 → relabel A f 0 v = decide (v ≤ D) := fun v hv h => by
    rw [relabel_eq (by omega) hv]
    exact hf.root v hv h
  refine ⟨D, f, hD, hsymm, hroot, ?_, ?_, ?_⟩
  · intro v hv
    have e : (others v v).countP (relabel A f v)
        = (others v v).countP (fun w => A (f v) (f w)) :=
      List.countP_congr fun w hw => by rw [relabel_eq hv (mem_others hw)]
    rw [e, count_others hf.perm (A (f v)) hv hv]
    exact hf.max _ (hf.perm.lt hv)
  · intro u v huv hv c hc
    have hu : u < 28 := by omega
    rw [relabel_eq hu hv] at hc
    have e : (others u v).countP (fun w => (relabel A f u w == c) && (relabel A f v w == c))
        = (others u v).countP (fun w => (A (f u) (f w) == c) && (A (f v) (f w) == c)) :=
      List.countP_congr fun w hw => by
        rw [relabel_eq hu (mem_others hw), relabel_eq hv (mem_others hw)]
    rw [e, count_others hf.perm (fun w => (A (f u) w == c) && (A (f v) w == c)) hu hv]
    have hne : f u ≠ f v := fun h => by
      have := hf.perm.inj hu hv h
      omega
    exact hA.page _ _ (hf.perm.lt hu) (hf.perm.lt hv) hne c hc
  · intro p hp
    obtain ⟨hi1, hi, hj, hj1, hblock⟩ := mem_swaps hD hp
    let t := swap p.1 p.2
    have ht0 : t 0 = 0 := by
      simp only [t, swap]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have htne : ∀ v, v ≠ 0 → t v ≠ 0 := fun v hv => by
      simp only [t, swap]
      repeat' split
      all_goals omega
    have htD : ∀ v, decide (t v ≤ D) = decide (v ≤ D) := fun v => by
      simp only [t, swap]
      split
      · rename_i h
        rw [h, hblock]
      · split
        · rename_i h
          rw [h, hblock]
        · rfl
    have htlt : ∀ v, v < 28 → t v < 28 := fun v hv => swap_lt hi hj hv
    have htperm : Perm t := perm_swap hi hj
    have hft : Rooted A D (f ∘ t) := by
      refine ⟨hf.perm.comp htperm, hf.max, fun v hv h => ?_⟩
      simp only [Function.comp, ht0]
      rw [hf.root _ (htlt v hv) (htne v h), htD]
    have hle : code (f ∘ t) ≤ code f := hmax _ (hbound _) ⟨_, hft, rfl⟩
    have hcomp : ∀ q ∈ allPairs, relabel A (f ∘ t) q.1 q.2 = relabel A f (t q.1) (t q.2) := by
      intro q hq
      have hq' := mem_allPairs hq
      have h1 : q.1 < 28 := by omega
      rw [relabel_eq h1 hq'.2, relabel_eq (htlt _ h1) (htlt _ hq'.2)]
      rfl
    unfold movedPairs
    rw [geq_filter]
    · apply geq_of_bits
      rw [List.map_map, List.map_map]
      refine Nat.le_trans (Nat.le_of_eq (congrArg bits ?_)) hle
      exact List.map_congr_left fun q hq => (hcomp q hq).symm
    · intro q hq hmoved
      have hq' := mem_allPairs hq
      have h1 : q.1 < 28 := by omega
      show relabel A f q.1 q.2 = relabel A f (t q.1) (t q.2)
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hmoved
      rcases hmoved with h | h
      · have h2 : q.2 ≠ 0 := by omega
        rw [h, ht0, hroot _ hq'.2 h2, hroot _ (htlt _ hq'.2) (htne _ h2), htD]
      · rcases evar_inj (htlt _ h1) (htlt _ hq'.2) h1 hq'.2 h with ⟨a, b⟩ | ⟨a, b⟩
        · change t q.1 = q.1 at a
          change t q.2 = q.2 at b
          rw [a, b]
        · change t q.1 = q.2 at a
          change t q.2 = q.1 at b
          rw [a, b, hsymm]

/-! ### The theorem -/

theorem arrows_28 : Arrows 28 := by
  intro G hs _
  apply Classical.byContradiction
  intro hno
  rw [not_or] at hno
  let A (u v : Nat) : Bool := if h : u < 28 ∧ v < 28 then G ⟨u, h.1⟩ ⟨v, h.2⟩ else false
  have hA : Free A := by
    refine ⟨fun u v => ?_, fun u v hu hv hne c hc => ?_⟩
    · simp only [A]
      by_cases h : u < 28 ∧ v < 28
      · rw [dite_eq_left h, dite_eq_left h.symm, hs]
      · rw [dite_eq_right h, dite_eq_right (fun h' => h h'.symm)]
    · have hUV : (⟨u, hu⟩ : Fin 28) ≠ ⟨v, hv⟩ := fun h => hne (Fin.mk.inj h)
      have hc' : G ⟨u, hu⟩ ⟨v, hv⟩ = c := by simpa [A, hu, hv] using hc
      have hb : ¬ HasBook G c (if c then 3 else 11) := by
        cases c
        · exact hno.2
        · exact hno.1
      have hlt : common G c ⟨u, hu⟩ ⟨v, hv⟩ < (if c then 3 else 11) :=
        Nat.lt_of_not_le fun h => hb ⟨_, _, hUV, hc', h⟩
      have e : (others u v).countP (fun w => (A u w == c) && (A v w == c))
          = common G c ⟨u, hu⟩ ⟨v, hv⟩ := by
        unfold others common
        rw [List.countP_filter, ← (by decide : (List.finRange 28).map Fin.val = List.range 28), List.countP_map]
        refine List.countP_congr fun w _ => ?_
        have h1 : ((w.val != u) = (w != ⟨u, hu⟩)) := by
          rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
        have h2 : ((w.val != v) = (w != ⟨v, hv⟩)) := by
          rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
        have h3 : A u w.val = G ⟨u, hu⟩ w := by simp [A, hu, w.isLt]
        have h4 : A v w.val = G ⟨v, hv⟩ w := by simp [A, hv, w.isLt]
        simp only [Function.comp, h1, h2, h3, h4, Bool.and_eq_true]
        exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨⟨c, d⟩, a⟩, b⟩,
          fun ⟨⟨⟨c, d⟩, a⟩, b⟩ => ⟨⟨a, b⟩, c, d⟩⟩
      rw [e]
      cases c <;> simp at hlt ⊢ <;> omega
  obtain ⟨D, f, hD, hR⟩ := exists_root hA
  obtain ⟨hwf, hunsat⟩ := refuted_all D hD
  exact refute hD hR hwf hunsat

theorem arrows_succ {N : Nat} (h : Arrows N) : Arrows (N + 1) := by
  intro G hs hi
  have mono : ∀ c (u v : Fin N),
      common (fun a b => G a.castSucc b.castSucc) c u v ≤ common G c u.castSucc v.castSucc := by
    intro c u v
    unfold common
    rw [List.finRange_succ_last, List.countP_append, List.countP_map]
    refine Nat.le_trans (Nat.le_of_eq (List.countP_congr fun w _ => ?_)) (Nat.le_add_right _ _)
    have key : ∀ x : Fin N, (w.castSucc != x.castSucc) = (w != x) := fun x => by
      rw [Bool.eq_iff_iff]; simp [Fin.ext_iff]
    simp only [Function.comp, key]
  have lift : ∀ c k, HasBook (fun a b : Fin N => G a.castSucc b.castSucc) c k → HasBook G c k := by
    rintro c k ⟨u, v, hne, hc, hk⟩
    refine ⟨u.castSucc, v.castSucc, fun e => hne ?_, hc, Nat.le_trans hk (mono c u v)⟩
    simpa [Fin.ext_iff] using e
  rcases h (fun a b => G a.castSucc b.castSucc) (fun _ _ => hs _ _) (fun _ => hi _) with h | h
  · exact Or.inl (lift _ _ h)
  · exact Or.inr (lift _ _ h)

theorem arrows_mono {M N : Nat} (hMN : M ≤ N) (h : Arrows M) : Arrows N := by
  induction hMN with
  | refl => exact h
  | step _ ih => exact arrows_succ ih

/-- **R(B₃, B₁₁) = 28.** -/
theorem book_ramsey_B3_B11 : Arrows 28 ∧ ∀ N, N < 28 → ¬ Arrows N :=
  ⟨arrows_28, fun _ hN h => not_arrows_27 (arrows_mono (Nat.le_of_lt_succ hN) h)⟩

end Book

#print axioms Book.book_ramsey_B3_B11
