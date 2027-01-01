/-
The determinant formula for shapes with at most three rows: the number of fillings of the Young
diagram with `0, …, m` that weakly increase along rows and columns is `omega l m`, where `l` lists
the row lengths.  With `Columns.lean` this gives Theorem 3.5 for shapes with at most three columns.

Proof: both sides satisfy the same recursion in `m` (sum over the sub-diagrams filled by the values
below the largest one), and both equal `1` at `m = 0`.
-/
import Columns

open Polynomial Finset

namespace NaturalDescents

/-! ### The determinant side -/

/-- the `(i, j)` entry of the determinant `omega`, for a row of length `a` -/
def Ent (a i j m : ℕ) : ℤ := if j ≤ m + i then ((a + m).choose (m + i - j) : ℤ) else 0

def det3 (u v w : ℕ → ℤ) : ℤ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem omega_three (a b c m : ℕ) :
    omega ![a, b, c] m
      = det3 (fun j => Ent a 0 j m) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m) := by
  rw [omega, Matrix.det_fin_three]
  simp [det3, Ent]
  ring

theorem Ent_pascal (b i j m : ℕ) : Ent b i j m = Ent b i j (m + 1) - Ent b (i + 1) j m := by
  unfold Ent
  by_cases h : j ≤ m + i
  · rw [if_pos h, if_pos (show j ≤ m + 1 + i by omega), if_pos (show j ≤ m + (i + 1) by omega),
      show m + 1 + i - j = (m + i - j) + 1 by omega, show m + (i + 1) - j = (m + i - j) + 1 by omega,
      show b + (m + 1) = (b + m) + 1 by omega, Nat.choose_succ_succ']
    push_cast
    ring
  · rw [if_neg h]
    by_cases h' : j = m + i + 1
    · rw [if_pos (show j ≤ m + 1 + i by omega), if_pos (show j ≤ m + (i + 1) by omega),
        show m + 1 + i - j = 0 by omega, show m + (i + 1) - j = 0 by omega]
      simp
    · rw [if_neg (show ¬ j ≤ m + 1 + i by omega), if_neg (show ¬ j ≤ m + (i + 1) by omega)]
      simp

theorem Ent_step (l i j m : ℕ) : Ent (l + 1) i j m = Ent (l + 1) i j (m + 1) - Ent l i j (m + 1) := by
  unfold Ent
  by_cases h : j ≤ m + i
  · rw [if_pos h, if_pos (show j ≤ m + 1 + i by omega), if_pos (show j ≤ m + 1 + i by omega),
      show m + 1 + i - j = (m + i - j) + 1 by omega,
      show l + 1 + (m + 1) = (l + m + 1) + 1 by omega, show l + 1 + m = l + m + 1 by omega,
      show l + (m + 1) = l + m + 1 by omega, Nat.choose_succ_succ' (l + m + 1)]
    push_cast
    ring
  · rw [if_neg h]
    by_cases h' : j = m + i + 1
    · rw [if_pos (show j ≤ m + 1 + i by omega), if_pos (show j ≤ m + 1 + i by omega),
        show m + 1 + i - j = 0 by omega]
      simp
    · rw [if_neg (show ¬ j ≤ m + 1 + i by omega), if_neg (show ¬ j ≤ m + 1 + i by omega)]
      simp

theorem sum_Ent (b l i j m : ℕ) (h : b ≤ l) :
    ∑ a ∈ Icc b l, Ent a i j m = Ent l i j (m + 1) - Ent b (i + 1) j m := by
  induction l, h using Nat.le_induction with
  | base => rw [Icc_self, sum_singleton, ← Ent_pascal]
  | succ l hl ih =>
    rw [sum_Icc_succ_top (by omega), ih, Ent_step l i j m]
    ring

theorem det3_sum1 {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℤ) (v w : ℕ → ℤ) :
    ∑ x ∈ s, det3 (u x) v w = det3 (fun j => ∑ x ∈ s, u x j) v w := by
  simp only [det3, sum_add_distrib, sum_sub_distrib, sum_mul]

theorem det3_sum2 {ι : Type*} (s : Finset ι) (u : ℕ → ℤ) (v : ι → ℕ → ℤ) (w : ℕ → ℤ) :
    ∑ x ∈ s, det3 u (v x) w = det3 u (fun j => ∑ x ∈ s, v x j) w := by
  simp only [det3, mul_sub, sum_mul, mul_sum, sum_add_distrib, sum_sub_distrib]

theorem det3_sum3 {ι : Type*} (s : Finset ι) (u v : ℕ → ℤ) (w : ι → ℕ → ℤ) :
    ∑ x ∈ s, det3 u v (w x) = det3 u v (fun j => ∑ x ∈ s, w x j) := by
  simp only [det3, mul_sub, sum_mul, mul_sum, sum_add_distrib, sum_sub_distrib]

theorem det_step (l0 l1 l2 m : ℕ) (h1 : l1 ≤ l0) (h2 : l2 ≤ l1) :
    ∑ c ∈ range (l2 + 1), ∑ b ∈ Icc c l1, ∑ a ∈ Icc b l0,
        det3 (fun j => Ent a 0 j m) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m)
      = det3 (fun j => Ent l0 0 j (m + 1)) (fun j => Ent l1 1 j (m + 1))
          (fun j => Ent l2 2 j (m + 1)) := by
  have inner : ∀ c ∈ range (l2 + 1), ∑ b ∈ Icc c l1, ∑ a ∈ Icc b l0,
        det3 (fun j => Ent a 0 j m) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m)
      = det3 (fun j => Ent l0 0 j (m + 1)) (fun j => Ent l1 1 j (m + 1))
          (fun j => Ent c 2 j m) := by
    intro c hc
    rw [mem_range] at hc
    have ha : ∀ b ∈ Icc c l1, ∑ a ∈ Icc b l0,
          det3 (fun j => Ent a 0 j m) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m)
        = det3 (fun j => Ent l0 0 j (m + 1)) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m) := by
      intro b hb
      rw [mem_Icc] at hb
      have e : (fun j => ∑ a ∈ Icc b l0, Ent a 0 j m)
          = fun j => Ent l0 0 j (m + 1) - Ent b 1 j m :=
        funext fun j => sum_Ent b l0 0 j m (by omega)
      rw [det3_sum1, e]
      unfold det3
      ring
    have e : (fun j => ∑ b ∈ Icc c l1, Ent b 1 j m)
        = fun j => Ent l1 1 j (m + 1) - Ent c 2 j m :=
      funext fun j => sum_Ent c l1 1 j m (by omega)
    rw [sum_congr rfl ha, det3_sum2, e]
    unfold det3
    ring
  have e : (fun j => ∑ c ∈ range (l2 + 1), Ent c 2 j m)
      = fun j => Ent l2 2 j (m + 1) - Ent 0 3 j m := by
    funext j
    rw [show range (l2 + 1) = Icc 0 l2 by
      ext x; simp only [mem_range, mem_Icc]; omega]
    exact sum_Ent 0 l2 2 j m (by omega)
  rw [sum_congr rfl inner, det3_sum3, e]
  have z : ∀ j, j < 3 → Ent 0 3 j m = 0 := by
    intro j hj
    unfold Ent
    rw [if_pos (show j ≤ m + 3 by omega), Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  simp only [det3, z 0 (by omega), z 1 (by omega), z 2 (by omega), sub_zero]

/-! ### The counting side -/

/-- the Young diagram with three rows of lengths `a ≥ b ≥ c` -/
def three (a b c : ℕ) : YoungDiagram where
  cells := ({0} ×ˢ range a) ∪ ({1} ×ˢ range (min a b)) ∪ ({2} ×ˢ range (min (min a b) c))
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hx
    simp only [coe_union, coe_product, coe_singleton, coe_range, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_Iio] at hx ⊢
    have h1 : i' ≤ i := hle.1
    have h2 : j' ≤ j := hle.2
    omega

theorem mem_three (a b c i j : ℕ) :
    (i, j) ∈ three a b c
      ↔ (i = 0 ∧ j < a) ∨ (i = 1 ∧ j < min a b) ∨ (i = 2 ∧ j < min (min a b) c) := by
  rw [← YoungDiagram.mem_cells]
  simp only [three, mem_union, mem_product, mem_singleton, mem_range, or_assoc]

theorem rowLen_eq_of {ν : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ ν ↔ j < n) :
    ν.rowLen i = n := by
  have h' : ∀ j, j < ν.rowLen i ↔ j < n := fun j =>
    (YoungDiagram.mem_iff_lt_rowLen).symm.trans (h j)
  have h1 := h' n
  have h2 := h' (ν.rowLen i)
  omega

theorem eq_three (ν : YoungDiagram) (h3 : ∀ x ∈ ν, x.1 < 3) :
    ν = three (ν.rowLen 0) (ν.rowLen 1) (ν.rowLen 2) := by
  have h1 : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by omega)
  have h2 : ν.rowLen 2 ≤ ν.rowLen 1 := ν.rowLen_anti 1 2 (by omega)
  refine SetLike.ext fun ⟨i, j⟩ => ?_
  rw [mem_three]
  constructor
  · intro h
    have hi : i < 3 := h3 _ h
    have hj : j < ν.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 h
    interval_cases i <;> omega
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hj⟩ | ⟨rfl, hj⟩) <;> exact YoungDiagram.mem_iff_lt_rowLen.2 (by omega)

/-- the cells carrying a value at most `m` -/
def low (μ : YoungDiagram) {m : ℕ} (f : μ.cells → Fin (m + 2)) (hf : Monotone f) : YoungDiagram where
  cells := (μ.cells.attach.filter fun x => (f x).val ≤ m).map (Function.Embedding.subtype _)
  isLowerSet := by
    intro x y hle hx
    rw [mem_coe, mem_map] at hx ⊢
    obtain ⟨⟨z, hz⟩, hv, rfl⟩ := hx
    rw [mem_filter] at hv
    have hy : y ∈ μ.cells := μ.isLowerSet hle hz
    refine ⟨⟨y, hy⟩, mem_filter.2 ⟨mem_attach _ _, ?_⟩, rfl⟩
    have := Fin.le_def.1 (hf (show (⟨y, hy⟩ : μ.cells) ≤ ⟨z, hz⟩ from hle))
    omega

theorem mem_low (μ : YoungDiagram) {m : ℕ} (f : μ.cells → Fin (m + 2)) (hf : Monotone f)
    (x : ℕ × ℕ) : x ∈ low μ f hf ↔ ∃ h : x ∈ μ.cells, (f ⟨x, h⟩).val ≤ m := by
  rw [← YoungDiagram.mem_cells]
  change x ∈ (μ.cells.attach.filter fun x => (f x).val ≤ m).map (Function.Embedding.subtype _) ↔ _
  rw [mem_map]
  constructor
  · rintro ⟨⟨z, hz⟩, hv, rfl⟩
    exact ⟨hz, (mem_filter.1 hv).2⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨x, h⟩, mem_filter.2 ⟨mem_attach _ _, hv⟩, rfl⟩

/-- fillings with values at most `m` below the diagram `ν`, and `m + 1` elsewhere -/
def fiberEquiv (μ ν : YoungDiagram) (m : ℕ) (hsub : ∀ x ∈ ν.cells, x ∈ μ.cells) :
    {f : {f : μ.cells → Fin (m + 2) // Monotone f} // low μ f.1 f.2 = ν}
      ≃ {g : ν.cells → Fin (m + 1) // Monotone g} where
  toFun f :=
    ⟨fun x => ⟨(f.1.1 ⟨x.1, hsub _ x.2⟩).val, by
      have hx : x.1 ∈ low μ f.1.1 f.1.2 := by rw [f.2]; exact x.2
      obtain ⟨_, hv⟩ := (mem_low _ _ _ _).1 hx
      exact Nat.lt_succ_of_le hv⟩,
    fun x y h => Fin.le_def.2 (Fin.le_def.1 (f.1.2
      (show (⟨x.1, hsub _ x.2⟩ : μ.cells) ≤ ⟨y.1, hsub _ y.2⟩ from h)))⟩
  invFun g :=
    have mono : Monotone fun x : μ.cells =>
        if h : x.1 ∈ ν.cells then (g.1 ⟨x.1, h⟩).castSucc else Fin.last (m + 1) := by
      intro x y h
      dsimp only
      by_cases hy : y.1 ∈ ν.cells
      · have hx : x.1 ∈ ν.cells := ν.isLowerSet (show x.1 ≤ y.1 from h) hy
        rw [dif_pos hx, dif_pos hy]
        exact Fin.castSucc_le_castSucc_iff.2 (g.2 (show (⟨x.1, hx⟩ : ν.cells) ≤ ⟨y.1, hy⟩ from h))
      · rw [dif_neg hy]
        exact Fin.le_last _
    ⟨⟨_, mono⟩, by
      refine SetLike.ext fun x => ?_
      rw [mem_low, ← YoungDiagram.mem_cells]
      constructor
      · rintro ⟨h, hv⟩
        by_contra hx
        dsimp only at hv
        rw [dif_neg hx, Fin.val_last] at hv
        omega
      · intro hx
        refine ⟨hsub _ hx, ?_⟩
        dsimp only
        rw [dif_pos hx, Fin.val_castSucc]
        exact Nat.le_of_lt_succ (g.1 ⟨x, hx⟩).2⟩
  left_inv f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    dsimp only
    by_cases hx : x.1 ∈ ν.cells
    · rw [dif_pos hx]
      exact Fin.ext rfl
    · rw [dif_neg hx]
      have : ¬ (f.1.1 x).val ≤ m := fun hv => hx (by
        have h : x.1 ∈ low μ f.1.1 f.1.2 := (mem_low _ _ _ _).2 ⟨x.2, hv⟩
        rw [f.2] at h
        exact h)
      have := (f.1.1 x).2
      exact Fin.ext (by rw [Fin.val_last]; omega)
  right_inv g := by
    refine Subtype.ext (funext fun x => Fin.ext ?_)
    dsimp only
    rw [dif_pos x.2]
    rfl

/-- the count of fillings of the three-row shape, by recursion on the largest value -/
def cnt : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | m + 1, a, b, c =>
    ∑ c' ∈ range (c + 1), ∑ b' ∈ Icc c' b, ∑ a' ∈ Icc b' a, cnt m a' b' c'

theorem ppCount_zero (μ : YoungDiagram) : ppCount μ 0 = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun f g => ?_⟩, ⟨⟨fun _ => 0, fun _ _ _ => le_refl _⟩⟩⟩
  exact Subtype.ext (funext fun x => Subsingleton.elim _ _)

open Classical in
theorem ppCount_succ (l0 l1 l2 m : ℕ) (h1 : l1 ≤ l0) (h2 : l2 ≤ l1) :
    ppCount (three l0 l1 l2) (m + 1)
      = ∑ c ∈ range (l2 + 1), ∑ b ∈ Icc c l1, ∑ a ∈ Icc b l0, ppCount (three a b c) m := by
  set μ := three l0 l1 l2 with hμ
  set S := (range (l2 + 1)).sigma fun c => (Icc c l1).sigma fun b => Icc b l0 with hS
  set rows : {f : μ.cells → Fin (m + 2) // Monotone f} → Σ _ : ℕ, Σ _ : ℕ, ℕ := fun f =>
    ⟨(low μ f.1 f.2).rowLen 2, (low μ f.1 f.2).rowLen 1, (low μ f.1 f.2).rowLen 0⟩ with hrows
  have hlow3 : ∀ f : {f : μ.cells → Fin (m + 2) // Monotone f}, ∀ x ∈ low μ f.1 f.2, x ∈ μ := by
    intro f x hx
    obtain ⟨h, _⟩ := (mem_low _ _ _ _).1 hx
    exact h
  have hrow3 : ∀ x : ℕ × ℕ, x ∈ μ → x.1 < 3 := by
    rintro ⟨i, j⟩ h
    rw [hμ, mem_three] at h
    dsimp only
    omega
  have maps : ∀ f ∈ (univ : Finset {f : μ.cells → Fin (m + 2) // Monotone f}), rows f ∈ S := by
    intro f _
    set ν := low μ f.1 f.2 with hν
    have a1 : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by omega)
    have a2 : ν.rowLen 2 ≤ ν.rowLen 1 := ν.rowLen_anti 1 2 (by omega)
    have bound : ∀ i n, (i, n) ∉ μ → ν.rowLen i ≤ n := by
      intro i n hn
      by_contra hc
      exact hn (hlow3 f _ (YoungDiagram.mem_iff_lt_rowLen.2 (by omega)))
    have b0 : ν.rowLen 0 ≤ l0 := bound 0 l0 (by rw [hμ, mem_three]; omega)
    have b1 : ν.rowLen 1 ≤ l1 := bound 1 l1 (by rw [hμ, mem_three]; omega)
    have b2 : ν.rowLen 2 ≤ l2 := bound 2 l2 (by rw [hμ, mem_three]; omega)
    simp only [hrows, hS, mem_sigma, mem_range, mem_Icc, ← hν]
    omega
  have fiber : ∀ t ∈ S, (univ.filter fun f => rows f = t).card
      = ppCount (three t.2.2 t.2.1 t.1) m := by
    rintro ⟨c, b, a⟩ ht
    simp only [hS, mem_sigma, mem_range, mem_Icc] at ht
    have hsub : ∀ x ∈ (three a b c).cells, x ∈ μ.cells := by
      rintro ⟨i, j⟩ h
      rw [YoungDiagram.mem_cells, mem_three] at h
      rw [hμ, YoungDiagram.mem_cells, mem_three]
      omega
    have iff : ∀ f, rows f = ⟨c, b, a⟩ ↔ low μ f.1 f.2 = three a b c := by
      intro f
      constructor
      · intro h
        simp only [hrows, Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨e2, e1, e0⟩ := h
        rw [← e0, ← e1, ← e2]
        exact eq_three _ fun x hx => hrow3 x (hlow3 f x hx)
      · intro h
        have r0 : (three a b c).rowLen 0 = a := rowLen_eq_of fun j => by rw [mem_three]; omega
        have r1 : (three a b c).rowLen 1 = b := rowLen_eq_of fun j => by rw [mem_three]; omega
        have r2 : (three a b c).rowLen 2 = c := rowLen_eq_of fun j => by rw [mem_three]; omega
        simp only [hrows, h, r0, r1, r2]
    rw [← Fintype.card_subtype, ppCount, Nat.card_eq_fintype_card]
    exact Fintype.card_congr ((Equiv.subtypeEquivRight iff).trans (fiberEquiv μ _ m hsub))
  have total : ppCount μ (m + 1) = ∑ t ∈ S, ppCount (three t.2.2 t.2.1 t.1) m := by
    rw [ppCount, Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_fiberwise maps]
    exact sum_congr rfl fiber
  rw [total, hS, sum_sigma]
  exact sum_congr rfl fun c _ => sum_sigma _ _ _

theorem ppCount_cnt (m : ℕ) : ∀ a b c, b ≤ a → c ≤ b → ppCount (three a b c) m = cnt m a b c := by
  induction m with
  | zero => intro a b c _ _; exact ppCount_zero _
  | succ m ih =>
    intro a b c h1 h2
    rw [ppCount_succ a b c m h1 h2, cnt]
    refine sum_congr rfl fun c' _ => sum_congr rfl fun b' hb => sum_congr rfl fun a' ha => ?_
    rw [mem_Icc] at hb ha
    exact ih a' b' c' ha.1 hb.1

theorem cnt_det (m : ℕ) : ∀ a b c, b ≤ a → c ≤ b → (cnt m a b c : ℤ)
    = det3 (fun j => Ent a 0 j m) (fun j => Ent b 1 j m) (fun j => Ent c 2 j m) := by
  induction m with
  | zero => intro a b c _ _; simp [cnt, det3, Ent]
  | succ m ih =>
    intro a b c h1 h2
    rw [← det_step a b c m h1 h2, cnt]
    push_cast
    refine sum_congr rfl fun c' _ => sum_congr rfl fun b' hb => sum_congr rfl fun a' ha => ?_
    rw [mem_Icc] at hb ha
    exact ih a' b' c' ha.1 hb.1

/-- **The determinant formula**, at most three rows. -/
theorem ppCount_eq_omega (μ : YoungDiagram) (h3 : ∀ x ∈ μ, x.1 < 3) (m : ℕ) :
    (ppCount μ m : ℤ) = omega ![μ.rowLen 0, μ.rowLen 1, μ.rowLen 2] m := by
  have h1 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by omega)
  have h2 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by omega)
  have e : ppCount μ m = cnt m (μ.rowLen 0) (μ.rowLen 1) (μ.rowLen 2) := by
    conv_lhs => rw [eq_three μ h3]
    exact ppCount_cnt m _ _ _ h1 h2
  rw [e, omega_three]
  exact cnt_det m _ _ _ h1 h2

/-- **Theorem 3.5 for columns**: a shape with at most three columns (the transpose of a shape `μ`
with at most three rows) has a numerator with only real zeros. -/
theorem at_most_three_columns (μ : YoungDiagram) (h3 : ∀ x ∈ μ, x.1 < 3) (P : ℤ[X])
    (hP : IsNumerator (∑ i, ![μ.rowLen 0, μ.rowLen 1, μ.rowLen 2] i)
      (fun m => (ppCount μ.transpose m : ℤ)) P) :
    (P.map (Int.castRingHom ℝ)).Splits := by
  have h1 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (by omega)
  have h2 : μ.rowLen 2 ≤ μ.rowLen 1 := μ.rowLen_anti 1 2 (by omega)
  refine three_columns μ _ ?_ (ppCount_eq_omega μ h3) P hP
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega

end NaturalDescents

#print axioms NaturalDescents.ppCount_eq_omega
#print axioms NaturalDescents.at_most_three_columns
