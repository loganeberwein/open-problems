/-
From a counterexample to `TraceHitting` to a model of the clause encoding.
The traces are sorted by size, and among all relabellings with sorted sizes we take one whose
incidence matrix is lexicographically largest; its rows and its equal-size columns are then
in lexicographic order.
-/
import Hypergraph5.TH.Enc
import Hypergraph5.Target20
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.Tuple.Sort

namespace TH

open Finset

theorem countP_range (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = ∑ i : Fin n, (if q i then 1 else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if q i then 1 else 0)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, sum_range_succ, List.countP_singleton]

theorem countP_replicated (g : ℕ → ℕ) (q : ℕ → Bool) (l : List ℕ) :
    (l.flatMap fun j => List.replicate (g j) j).countP q =
      (l.map fun j => if q j then g j else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_replicate, List.map_cons,
      List.sum_cons]

theorem sum_map_range (n : ℕ) (g : ℕ → ℕ) : ((List.range n).map g).sum = ∑ i : Fin n, g i := by
  rw [Fin.sum_univ_eq_sum_range g]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem le_iff_lt_card {b : ℕ} {f : Fin b → ℕ} (hf : Monotone f) (s : ℕ) (j : Fin b) :
    f j ≤ s ↔ (j : ℕ) < (univ.filter fun i => f i ≤ s).card := by
  constructor
  · intro h
    have hsub : Iic j ⊆ univ.filter fun i => f i ≤ s := fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (hf (mem_Iic.mp hi)).trans h⟩
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have hsub : (univ.filter fun i => f i ≤ s) ⊆ Iio j := by
      intro i hi
      rw [mem_Iio]
      by_contra hij
      exact hc ((hf (not_lt.mp hij)).trans (mem_filter.mp hi).2)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- A monotone list of sizes between 2 and 5 is determined by how many there are of each. -/
theorem sizes_eq {b : ℕ} {f : Fin b → ℕ} (hf : Monotone f) (h : ∀ j, 2 ≤ f j ∧ f j ≤ 5) :
    ∃ n2 n3 n4 : ℕ, n2 + n3 + n4 ≤ b ∧ ∀ j : Fin b, f j = sz n2 n3 n4 j := by
  have mono : ∀ s t : ℕ, s ≤ t →
      (univ.filter fun i => f i ≤ s).card ≤ (univ.filter fun i => f i ≤ t).card :=
    fun s t hst => card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans hst⟩
  have h23 := mono 2 3 (by omega)
  have h34 := mono 3 4 (by omega)
  have h4b : (univ.filter fun i => f i ≤ 4).card ≤ b :=
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  refine ⟨(univ.filter fun i => f i ≤ 2).card,
    (univ.filter fun i => f i ≤ 3).card - (univ.filter fun i => f i ≤ 2).card,
    (univ.filter fun i => f i ≤ 4).card - (univ.filter fun i => f i ≤ 3).card, by omega,
    fun j => ?_⟩
  have i2 := le_iff_lt_card hf 2 j
  have i3 := le_iff_lt_card hf 3 j
  have i4 := le_iff_lt_card hf 4 j
  have := h j
  unfold sz
  split_ifs <;> omega

theorem exists_model (b : ℕ) (hb : b ≤ 15) (t : Fin b → Finset (Fin 14))
    (hsize : ∀ i, 2 ≤ (t i).card ∧ (t i).card ≤ 5)
    (hdeg : ∀ p, (univ.filter fun i => p ∈ t i).card = 4)
    (hcov : ∀ p q, p ≠ q → ∃ i, p ∈ t i ∧ q ∈ t i)
    (k : ℕ) (hno : ∀ Y : Finset (Fin 14), Y.card ≤ k → ¬ ∀ i, ∃ p ∈ Y, p ∈ t i) :
    ∃ n2 n3 n4 : ℕ, n2 + n3 + n4 ≤ b ∧ 3 * n2 + 2 * n3 + n4 + 56 = 5 * b ∧
      6 * n2 + 6 * n3 + 4 * n4 ≤ 42 ∧ Nonempty (Model ⟨b, k, n2, n3, n4⟩) := by
  classical
  -- choose the relabelling
  let S : Finset (Equiv.Perm (Fin 14) × Equiv.Perm (Fin b)) :=
    univ.filter fun g => Monotone fun j => (t (g.2 j)).card
  let key : Equiv.Perm (Fin 14) × Equiv.Perm (Fin b) → Lex (Fin 14 → Lex (Fin b → Bool)) :=
    fun g => toLex fun p => toLex fun j => decide (g.1 p ∈ t (g.2 j))
  have hS : S.Nonempty :=
    ⟨(Equiv.refl _, Tuple.sort fun i => (t i).card),
      mem_filter.mpr ⟨mem_univ _, Tuple.monotone_sort fun i => (t i).card⟩⟩
  obtain ⟨⟨π, σ⟩, hmem, hmax⟩ := exists_max_image S key hS
  have hmono : Monotone fun j => (t (σ j)).card := (mem_filter.mp hmem).2
  obtain ⟨n2, n3, n4, hle, hsz⟩ := sizes_eq hmono fun j => hsize (σ j)
  -- degrees and sizes after relabelling
  have hsize' : ∀ j : Fin b, (∑ p : Fin 14, if π p ∈ t (σ j) then 1 else 0) = sz n2 n3 n4 j := by
    intro j
    rw [Equiv.sum_comp π (fun p => if p ∈ t (σ j) then 1 else 0), sum_boole, ← hsz j]
    simp
  have hdeg' : ∀ p : Fin 14, (∑ j : Fin b, if π p ∈ t (σ j) then 1 else 0) = 4 := by
    intro p
    rw [Equiv.sum_comp σ (fun j => if π p ∈ t j then 1 else 0), sum_boole]
    simpa using hdeg (π p)
  -- deficiency of a point
  have hdef : ∀ p : Fin 14,
      (∑ j : Fin b, if π p ∈ t (σ j) then 5 - sz n2 n3 n4 j else 0) ≤ 3 := by
    intro p
    set T := univ.filter fun i => π p ∈ t i with hT
    have h13 : 13 ≤ ∑ i ∈ T, ((t i).card - 1) := by
      have hsub : univ.erase (π p) ⊆ T.biUnion fun i => (t i).erase (π p) := by
        intro q hq
        have hq' := (mem_erase.mp hq).1
        obtain ⟨i, hi, hqi⟩ := hcov (π p) q hq'.symm
        exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_erase.mpr ⟨hq', hqi⟩⟩
      have h1 := (card_le_card hsub).trans card_biUnion_le
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
      refine le_trans h1 (sum_le_sum fun i hi => ?_)
      rw [card_erase_of_mem (mem_filter.mp hi).2]
    have h4 : T.card = 4 := hdeg (π p)
    have hsum : ∑ i ∈ T, ((t i).card - 1) + ∑ i ∈ T, (5 - (t i).card) = 16 := by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 4) (fun i _ => by
        have := hsize i
        omega), sum_const, h4]
      rfl
    have hconv : (∑ j : Fin b, if π p ∈ t (σ j) then 5 - sz n2 n3 n4 j else 0) =
        ∑ i ∈ T, (5 - (t i).card) := by
      rw [hT, sum_filter, ← Equiv.sum_comp σ (fun i => if π p ∈ t i then 5 - (t i).card else 0)]
      exact sum_congr rfl fun j _ => by rw [← hsz j]
    omega
  -- the two counting identities
  have htot : ∑ j : Fin b, sz n2 n3 n4 j = 56 := by
    rw [← sum_congr rfl fun j _ => hsize' j, sum_comm, sum_congr rfl fun p _ => hdeg' p]
    simp
  have hcount : ∀ g : ℕ → ℕ, ∑ j : Fin b, g (sz n2 n3 n4 j) =
      n2 * g 2 + n3 * g 3 + n4 * g 4 + (b - (n2 + n3 + n4)) * g 5 := by
    intro g
    rw [Fin.sum_univ_eq_sum_range (fun j => g (sz n2 n3 n4 j))]
    have e : b = n2 + n3 + n4 + (b - (n2 + n3 + n4)) := by omega
    conv_lhs => rw [e]
    rw [sum_range_add, sum_range_add, sum_range_add]
    have c2 : ∑ x ∈ range n2, g (sz n2 n3 n4 x) = n2 * g 2 := by
      rw [sum_congr rfl (g := fun _ => g 2) fun x hx => by
        have := mem_range.mp hx
        rw [sz, if_pos this], sum_const, card_range, smul_eq_mul]
    have c3 : ∑ x ∈ range n3, g (sz n2 n3 n4 (n2 + x)) = n3 * g 3 := by
      rw [sum_congr rfl (g := fun _ => g 3) fun x hx => by
        have := mem_range.mp hx
        rw [sz, if_neg (by omega), if_pos (by omega)], sum_const, card_range, smul_eq_mul]
    have c4 : ∑ x ∈ range n4, g (sz n2 n3 n4 (n2 + n3 + x)) = n4 * g 4 := by
      rw [sum_congr rfl (g := fun _ => g 4) fun x hx => by
        have := mem_range.mp hx
        rw [sz, if_neg (by omega), if_neg (by omega), if_pos (by omega)], sum_const, card_range,
        smul_eq_mul]
    have c5 : ∑ x ∈ range (b - (n2 + n3 + n4)), g (sz n2 n3 n4 (n2 + n3 + n4 + x)) =
        (b - (n2 + n3 + n4)) * g 5 := by
      rw [sum_congr rfl (g := fun _ => g 5) fun x _ => by
        rw [sz, if_neg (by omega), if_neg (by omega), if_neg (by omega)], sum_const, card_range,
        smul_eq_mul]
    rw [c2, c3, c4, c5]
  have h56 : 3 * n2 + 2 * n3 + n4 + 56 = 5 * b := by
    have := hcount fun s => s
    omega
  have h42 : 6 * n2 + 6 * n3 + 4 * n4 ≤ 42 := by
    have h1 : ∑ p : Fin 14, (∑ j : Fin b, if π p ∈ t (σ j) then 5 - sz n2 n3 n4 j else 0) ≤
        42 := by
      refine (sum_le_sum fun p _ => hdef p).trans ?_
      simp
    have h2 : ∑ p : Fin 14, (∑ j : Fin b, if π p ∈ t (σ j) then 5 - sz n2 n3 n4 j else 0) =
        ∑ j : Fin b, sz n2 n3 n4 j * (5 - sz n2 n3 n4 j) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← hsize' j, sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    have h3 := hcount fun s => s * (5 - s)
    omega
  refine ⟨n2, n3, n4, hle, h56, h42, ?_⟩
  -- the matrix
  let x : ℕ → ℕ → Bool := fun p j =>
    if h : p < 14 ∧ j < b then decide (π ⟨p, h.1⟩ ∈ t (σ ⟨j, h.2⟩)) else false
  have hx : ∀ (p : Fin 14) (j : Fin b), x p j = decide (π p ∈ t (σ j)) := by
    intro p j
    simp [x, p.2, j.2]
  have hx' : ∀ p j (hp : p < 14) (hj : j < b),
      x p j = decide (π ⟨p, hp⟩ ∈ t (σ ⟨j, hj⟩)) := fun p j hp hj => hx ⟨p, hp⟩ ⟨j, hj⟩
  refine ⟨⟨x, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    change (List.range 14).countP (fun p => x p c) = sz n2 n3 n4 c
    rw [countP_range, ← hsize' ⟨c, hc⟩]
    exact sum_congr rfl fun p _ => by rw [hx' p c p.2 hc]; simp
  · intro p hp
    change (List.range b).countP (fun j => x p j) = 4
    rw [countP_range, ← hdeg' ⟨p, hp⟩]
    exact sum_congr rfl fun j _ => by rw [hx' p j hp j.2]; simp
  · intro p hp
    change ((List.range b).flatMap (fun j => List.replicate (5 - sz n2 n3 n4 j) j)).countP
      (fun j => x p j) ≤ 3
    rw [countP_replicated (fun j => 5 - sz n2 n3 n4 j), sum_map_range]
    refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) (hdef ⟨p, hp⟩)
    rw [hx' p j hp j.2]
    simp
  · intro p hp q hq hpq
    have hne : π ⟨p, hp⟩ ≠ π ⟨q, hq⟩ := fun h => hpq (by simpa using π.injective h)
    obtain ⟨i, hi, hi'⟩ := hcov _ _ hne
    refine ⟨(σ.symm i : ℕ), (σ.symm i).2, ?_, ?_⟩
    · rw [hx' p _ hp (σ.symm i).2]; simpa using hi
    · rw [hx' q _ hq (σ.symm i).2]; simpa using hi'
  · -- columns of equal size
    intro c hc heq m hm hpre hnext
    change c + 1 < b at hc
    change sz n2 n3 n4 c = sz n2 n3 n4 (c + 1) at heq
    by_contra hcur
    rw [Bool.not_eq_true] at hcur
    let c0 : Fin b := ⟨c, by omega⟩
    let c1 : Fin b := ⟨c + 1, hc⟩
    have hcard : (t (σ c0)).card = (t (σ c1)).card := by
      rw [hsz c0, hsz c1]; exact heq
    have hfun : (fun j => (t (((Equiv.swap c0 c1).trans σ) j)).card) =
        fun j => (t (σ j)).card := by
      funext j
      rw [Equiv.trans_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hcard]
      · rw [h2, hcard]
      · rfl
    have hg : (π, (Equiv.swap c0 c1).trans σ) ∈ S :=
      mem_filter.mpr ⟨mem_univ _, by rw [hfun]; exact hmono⟩
    refine absurd (hmax _ hg) (not_le.mpr ?_)
    have hsame : ∀ (p : Fin 14), (p : ℕ) < m → ∀ j : Fin b,
        (π p ∈ t (σ (Equiv.swap c0 c1 j)) ↔ π p ∈ t (σ j)) := by
      intro p hp j
      have h := hpre p hp
      rw [hx' p c p.2 (by omega), hx' p (c + 1) p.2 hc, decide_eq_decide] at h
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact h.symm
      · rw [h2]; exact h
      · rfl
    refine ⟨⟨m, hm⟩, fun p hp => ?_, ?_⟩
    · exact congrArg toLex (funext fun j => (decide_eq_decide.mpr (hsame p hp j)).symm)
    · refine ⟨c0, fun j hj => ?_, ?_⟩
      · have h0 : j ≠ c0 := ne_of_lt hj
        have h1 : j ≠ c1 := ne_of_lt (lt_trans hj (Fin.mk_lt_mk.mpr (by omega)))
        change decide (π ⟨m, hm⟩ ∈ t (σ j)) =
          decide (π ⟨m, hm⟩ ∈ t (σ (Equiv.swap c0 c1 j)))
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      · change decide (π ⟨m, hm⟩ ∈ t (σ c0)) <
          decide (π ⟨m, hm⟩ ∈ t (σ (Equiv.swap c0 c1 c0)))
        rw [Equiv.swap_apply_left]
        rw [hx' m c hm (by omega)] at hcur
        rw [hx' m (c + 1) hm hc] at hnext
        rw [show c0 = ⟨c, by omega⟩ from rfl, show c1 = ⟨c + 1, hc⟩ from rfl, hcur, hnext]
        exact Bool.false_lt_true
  · -- rows
    intro p hp m hm hpre hnext
    change m < b at hm
    by_contra hcur
    rw [Bool.not_eq_true] at hcur
    let p0 : Fin 14 := ⟨p, by omega⟩
    let p1 : Fin 14 := ⟨p + 1, by omega⟩
    have hg : ((Equiv.swap p0 p1).trans π, σ) ∈ S := mem_filter.mpr ⟨mem_univ _, hmono⟩
    refine absurd (hmax _ hg) (not_le.mpr ?_)
    refine ⟨p0, fun q hq => ?_, ?_⟩
    · have h0 : q ≠ p0 := ne_of_lt hq
      have h1 : q ≠ p1 := ne_of_lt (lt_trans hq (Fin.mk_lt_mk.mpr (by omega)))
      change toLex (fun j => decide (π q ∈ t (σ j))) =
        toLex (fun j => decide (π (Equiv.swap p0 p1 q) ∈ t (σ j)))
      rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    · refine ⟨⟨m, hm⟩, fun j hj => ?_, ?_⟩
      · change decide (π p0 ∈ t (σ j)) = decide (π (Equiv.swap p0 p1 p0) ∈ t (σ j))
        rw [Equiv.swap_apply_left]
        have h := hpre j hj
        rwa [hx' p j (by omega) j.2, hx' (p + 1) j (by omega) j.2] at h
      · change decide (π p0 ∈ t (σ ⟨m, hm⟩)) <
          decide (π (Equiv.swap p0 p1 p0) ∈ t (σ ⟨m, hm⟩))
        rw [Equiv.swap_apply_left]
        rw [hx' p m (by omega) hm] at hcur
        rw [hx' (p + 1) m (by omega) hm] at hnext
        rw [show p0 = ⟨p, by omega⟩ from rfl, show p1 = ⟨p + 1, by omega⟩ from rfl, hcur, hnext]
        exact Bool.false_lt_true
  · intro L hL hlt
    let Y : Finset (Fin 14) := (L.pmap (fun p (h : p < 14) => π ⟨p, h⟩) hlt).toFinset
    have hY : Y.card ≤ k :=
      (List.toFinset_card_le _).trans (by rw [List.length_pmap]; exact hL)
    have hmiss := hno Y hY
    push Not at hmiss
    obtain ⟨i, hi⟩ := hmiss
    refine ⟨(σ.symm i : ℕ), (σ.symm i).2, fun p hp => ?_⟩
    rw [hx' p _ (hlt p hp) (σ.symm i).2]
    have hmemY : π ⟨p, hlt p hp⟩ ∈ Y :=
      List.mem_toFinset.mpr (List.mem_pmap.mpr ⟨p, hp, rfl⟩)
    simpa using hi _ hmemY

end TH
