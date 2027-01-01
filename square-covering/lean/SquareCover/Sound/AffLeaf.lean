import SquareCover.Sound.AffLines

/-! From a finished accumulator to the mass of a square. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

theorem Out.extend {C W mi mj s n N : ℕ} {A A' : Acc} {ξ η τ : ℝ} {P Q : ℕ → ℝ → Prop} (h : Out C W mi mj s n A A' ξ η τ P) (hN : s + n ≤ N)
    (hP : ∀ i < N, ∀ y, Q i y → (s ≤ i ∧ i < s + n) ∧ P i y) : Out C W mi mj 0 N A A' ξ η τ Q := by
  intro m F hF
  obtain ⟨l, u, a, b⟩ := h m F fun i hi => by have := hF (s + i) (by omega); rwa [zero_add] at this
  refine ⟨fun i => if s ≤ i ∧ i < s + n then l i else 0, fun i => if s ≤ i ∧ i < s + n then u i else 0, fun i hi => ?_, ?_⟩
  · rw [zero_add]
    by_cases c : s ≤ i ∧ i < s + n
    · simp only [c, and_self, ite_true]
      obtain ⟨a1, a2⟩ := a (i - s) (by omega)
      rw [show s + (i - s) = i by omega] at a1 a2
      exact ⟨a1, fun y hy => a2 y (hP i hi y hy).2⟩
    · simp only [c, ite_false]
      exact ⟨le_rfl, fun y hy => absurd (hP i hi y hy).1 c⟩
  · rw [b]; congr 1
    simp only [zero_add]
    have e : ∑ i ∈ Finset.range n, (F (s + i) (u (s + i)) - F (s + i) (l (s + i))) = ∑ i ∈ Finset.Ico s (s + n), (F i (u i) - F i (l i)) := by
      rw [Finset.sum_Ico_eq_sum_range]; simp
    rw [e]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.Ico s (s + n)) (fun i hi => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hi; omega)) fun i _ hi => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_Ico.1 hi
      simp only [this, and_self, ite_true]
    · have : ¬ (s ≤ i ∧ i < s + n) := fun g => hi (Finset.mem_Ico.2 g)
      simp only [this, ite_false, sub_self]

/-- Points of an open unit square are close to the centre. -/
theorem sq_near {z p : ℝ × ℝ} {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hp : p ∈ openSq 1 z c s) : |p.1 - z.1| < 3 / 4 ∧ |p.2 - z.2| < 3 / 4 := by
  obtain ⟨a, b⟩ := hp
  rw [abs_lt] at a b
  have q : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 < 9 / 16 := by nlinarith
  have q' : (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 < 9 / 16 := by
    have : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 = (c ^ 2 + s ^ 2) * ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) := by unfold uc vc; ring
    rw [this, h, one_mul] at q; exact q
  constructor
  · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p.2 - z.2)]) (by norm_num)
  · exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p.1 - z.1)]) (by norm_num)

/-- The seven by seven cells carry the whole square. -/
theorem cells_total {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (fA : volume A ≠ ⊤) (hs : ∀ p ∈ A, 13 / 4 < p.1 ∧ p.1 ≤ 5 ∧ 13 / 4 < p.2 ∧ p.2 ≤ 5) :
    ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7, (volume (A ∩ cellR (13 + i) (13 + j))).toReal = (volume A).toReal := by
  have g : ∀ i j : ℕ, (volume (A ∩ cellR (13 + i) (13 + j))).toReal = (G A ((13 + ((i + 1 : ℕ) : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4) - G A ((13 + (i : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4)) -
      (G A ((13 + ((i + 1 : ℕ) : ℝ)) / 4) ((13 + (j : ℝ)) / 4) - G A ((13 + (i : ℝ)) / 4) ((13 + (j : ℝ)) / 4)) := by
    intro i j
    have := G_cell hA fA (X0 := (13 + (i : ℝ)) / 4) (X1 := (13 + ((i + 1 : ℕ) : ℝ)) / 4) (Y0 := (13 + (j : ℝ)) / 4) (Y1 := (13 + ((j + 1 : ℕ) : ℝ)) / 4)
      (by push_cast; linarith) (by push_cast; linarith)
    have e : cellR (13 + i) (13 + j) = Icc ((13 + (i : ℝ)) / 4) ((13 + ((i + 1 : ℕ) : ℝ)) / 4) ×ˢ Icc ((13 + (j : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4) := by
      unfold cellR; push_cast; simp only [add_assoc]
    rw [e]; linarith
  have z1 : ∀ X, G A X ((13 + ((0 : ℕ) : ℝ)) / 4) = 0 := fun X => by
    unfold G
    rw [show A ∩ {p : ℝ × ℝ | p.1 ≤ X ∧ p.2 ≤ (13 + ((0 : ℕ) : ℝ)) / 4} = ∅ from eq_empty_iff_forall_notMem.2 fun p ⟨h, _, b⟩ => by
      have := (hs p h).2.2.1; push_cast at b; linarith]; simp
  have z2 : ∀ Y, G A ((13 + ((0 : ℕ) : ℝ)) / 4) Y = 0 := fun Y => by
    unfold G
    rw [show A ∩ {p : ℝ × ℝ | p.1 ≤ (13 + ((0 : ℕ) : ℝ)) / 4 ∧ p.2 ≤ Y} = ∅ from eq_empty_iff_forall_notMem.2 fun p ⟨h, a, _⟩ => by
      have := (hs p h).1; push_cast at a; linarith]; simp
  have z3 : G A ((13 + ((7 : ℕ) : ℝ)) / 4) ((13 + ((7 : ℕ) : ℝ)) / 4) = (volume A).toReal := by
    unfold G
    rw [inter_eq_left.2 fun p h => ?_]
    have := hs p h
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  simp only [g, Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [show ∀ f : ℕ → ℝ, (∑ j ∈ Finset.range 7, f j) = ∑ j ∈ Finset.range 7, f j from fun _ => rfl]
  have tel : ∀ Y, ∑ i ∈ Finset.range 7, (G A ((13 + ((i + 1 : ℕ) : ℝ)) / 4) Y - G A ((13 + (i : ℝ)) / 4) Y) = G A ((13 + ((7 : ℕ) : ℝ)) / 4) Y := by
    intro Y
    rw [Finset.sum_range_sub (fun i : ℕ => G A ((13 + (i : ℝ)) / 4) Y) 7, z2, sub_zero]
  have : ∀ j : ℕ, ∑ i ∈ Finset.range 7, ((G A ((13 + ((i + 1 : ℕ) : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4) - G A ((13 + (i : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4)) -
      (G A ((13 + ((i + 1 : ℕ) : ℝ)) / 4) ((13 + (j : ℝ)) / 4) - G A ((13 + (i : ℝ)) / 4) ((13 + (j : ℝ)) / 4))) =
      G A ((13 + ((7 : ℕ) : ℝ)) / 4) ((13 + ((j + 1 : ℕ) : ℝ)) / 4) - G A ((13 + ((7 : ℕ) : ℝ)) / 4) ((13 + (j : ℝ)) / 4) := fun j => by
    rw [Finset.sum_sub_distrib, tel, tel]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_range_sub (fun j : ℕ => G A ((13 + ((7 : ℕ) : ℝ)) / 4) ((13 + (j : ℝ)) / 4)) 7, z1, sub_zero, z3]

/-- A sum over `40` terms that vanishes outside a window. -/
theorem window_sum (f : ℕ → ℝ) (g n : ℕ) (hg : g + 1 + n ≤ 40) (h0 : ∀ a < 40, (a < g + 1 ∨ g + 1 + n ≤ a) → f a = 0) :
    ∑ a ∈ Finset.range 40, f a = ∑ i ∈ Finset.range n, f (g + 1 + i) := by
  rw [← Finset.sum_subset (s₁ := Finset.Ico (g + 1) (g + 1 + n)) (fun i hi => Finset.mem_range.2 (by have := Finset.mem_Ico.1 hi; omega)) fun i hi hn =>
    h0 i (Finset.mem_range.1 hi) (by rw [Finset.mem_Ico] at hn; omega), Finset.sum_Ico_eq_sum_range]
  simp

theorem window_sum2 (f : ℕ → ℕ → ℝ) (g g' n : ℕ) (hg : g + 1 + n ≤ 40) (hg' : g' + 1 + n ≤ 40)
    (h0 : ∀ a b, (a < g + 1 ∨ g + 1 + n ≤ a) ∨ (b < g' + 1 ∨ g' + 1 + n ≤ b) → f a b = 0) :
    ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, f a b = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, f (g + 1 + i) (g' + 1 + j) := by
  rw [window_sum (fun a => ∑ b ∈ Finset.range 40, f a b) g n hg fun a _ h => Finset.sum_eq_zero fun b _ => h0 a b (.inl h)]
  rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range n)]
  exact Finset.sum_congr rfl fun i _ => window_sum (f (g + 1 + i)) g' n hg' fun b _ h => h0 _ b (.inr h)

set_option maxHeartbeats 800000 in
theorem leaf_mass {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hW : 0 < W) (hT : PackAff T M W lim l) {r gx gy : ℕ}
    (hr : r < 4) (hx : gx < 26) (hy : gy < 26) {A0 A1 A2 : Acc} {ξ η τ : ℝ} {P Q : ℕ → ℝ → Prop}
    (O1 : Out T.CV T.WV 40 1 0 8 A0 A1 ξ η τ P) (O2 : Out T.CH T.WH 1 40 0 8 A1 A2 ξ η τ Q) (hA0 : ∀ m, A0.val m ξ η τ = 0)
    {p' n' : ℕ} {q q' : ℕ → ℕ → ℕ}
    (hd : ∀ m, (dig p' m : ℝ) - dig n' m = dig A2.p0 m - dig A2.n0 m + ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7,
        ((dig ((T.cells.getD j []).getD i (0, 0)).1 m : ℝ) * q j i - dig ((T.cells.getD j []).getD i (0, 0)).2 m * q' j i))
    (hf : Acc.val { A2 with p0 := p', n0 := n' } (idx r gx gy) ξ η τ ≤ (dig T.L (idx r gx gy) : ℝ) - 2 ^ 47)
    {X Y c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hX : 0 ≤ X ∧ X ≤ 2 ^ 22) (hY : 0 ≤ Y ∧ Y ≤ 2 ^ 22) {Rp Rm : Set (ℝ × ℝ)} (fp : volume Rp ≠ ⊤)
    (sp : openSq 1 (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s ⊆ Rp) (sm : Rm ⊆ openSq 1 (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s)
    (ha : ∀ j < 7, ∀ i < 7, 16777216 * (volume (Rp ∩ cellR (13 + i) (13 + j))).toReal ≤ q j i ∧
      (q' j i : ℝ) ≤ 16777216 * (volume (Rm ∩ cellR (13 + i) (13 + j))).toReal)
    (cv : ∀ i : ℕ, i < 8 → ∀ y, ((13 + (i : ℝ)) / 4, y / 2 ^ 24 + 4) ∈ openSq 1 (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s → P i y)
    (ch : ∀ i : ℕ, i < 8 → ∀ y, (y / 2 ^ 24 + 4, (13 + (i : ℝ)) / 4) ∈ openSq 1 (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s → Q i y) :
    (M r).measure W (openSq 1 (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24) c s) ≤ ENNReal.ofReal (1 + lim / (W * 16777216)) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  set S₀ := openSq 1 (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s with hS₀
  set Sg := openSq 1 (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24) c s with hSg
  have m0 : MeasurableSet S₀ := measurable_openSq _ _ _
  have mg : MeasurableSet Sg := measurable_openSq _ _ _
  have f0 : volume S₀ ≠ ⊤ := ne_top_of_le_ne_top fp (measure_mono sp)
  have x1 : 0 ≤ X / 2 ^ 24 ∧ X / 2 ^ 24 ≤ 1 / 4 := ⟨div_nonneg hX.1 (by positivity), by rw [div_le_iff₀ (by positivity)]; linarith [hX.2]⟩
  have y1 : 0 ≤ Y / 2 ^ 24 ∧ Y / 2 ^ 24 ≤ 1 / 4 := ⟨div_nonneg hY.1 (by positivity), by rw [div_le_iff₀ (by positivity)]; linarith [hY.2]⟩
  -- the translate
  have shift : ∀ p : ℝ × ℝ, ((((gx : ℝ) - 12) / 4, ((gy : ℝ) - 12) / 4) + p ∈ Sg) ↔ p ∈ S₀ := by
    intro p
    have e1 : uc (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24) c s ((((gx : ℝ) - 12) / 4, ((gy : ℝ) - 12) / 4) + p) =
        uc (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s p := by unfold uc; simp only [Prod.fst_add, Prod.snd_add]; ring
    have e2 : vc (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24) c s ((((gx : ℝ) - 12) / 4, ((gy : ℝ) - 12) / 4) + p) =
        vc (X / 2 ^ 24 + 4, Y / 2 ^ 24 + 4) c s p := by unfold vc; simp only [Prod.fst_add, Prod.snd_add]; ring
    simp only [hSg, hS₀, openSq, mem_ofPred_eq, e1, e2]
  have volg : ∀ i j : ℕ, volume (Sg ∩ cellR (gx + 1 + i) (gy + 1 + j)) = volume (S₀ ∩ cellR (13 + i) (13 + j)) := by
    intro i j
    rw [← measure_preimage_add volume (((gx : ℝ) - 12) / 4, ((gy : ℝ) - 12) / 4) (Sg ∩ cellR (gx + 1 + i) (gy + 1 + j))]
    congr 1; ext p
    simp only [mem_preimage, mem_inter_iff, shift]
    refine and_congr_right fun _ => ?_
    simp only [cellR, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add]
    push_cast
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have ng := fun p hp => sq_near (z := (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24)) (p := p) h1 hp
  have ng' : ∀ p ∈ Sg, ((gx : ℝ) + 1) / 4 < p.1 ∧ p.1 < ((gx : ℝ) + 8) / 4 ∧ ((gy : ℝ) + 1) / 4 < p.2 ∧ p.2 < ((gy : ℝ) + 8) / 4 := by
    intro p hp
    obtain ⟨a, b⟩ := ng p hp
    rw [abs_lt] at a b
    simp only at a b
    exact ⟨by linarith [a.1], by linarith [a.2], by linarith [b.1], by linarith [b.2]⟩
  have fg : volume Sg ≠ ⊤ := by
    have : volume Sg = volume S₀ := by
      rw [← measure_preimage_add volume (((gx : ℝ) - 12) / 4, ((gy : ℝ) - 12) / 4) Sg]
      congr 1; ext p; exact shift p
    rw [this]; exact f0
  -- lines
  obtain ⟨lv, uv, V1, V2⟩ := O1 (idx r gx gy) (fun i z => cumR ((M r).V (gx + 1 + i)) 40 (((gy : ℝ) + 4) * 4194304 + z))
    fun i hi => by rw [zero_add]; exact link_v hT hr hx hy hi
  obtain ⟨lh, uh, H1, H2⟩ := O2 (idx r gx gy) (fun i z => cumR ((M r).H (gy + 1 + i)) 40 (((gx : ℝ) + 4) * 4194304 + z))
    fun i hi => by rw [zero_add]; exact link_h hT hr hx hy hi
  simp only [zero_add] at V1 V2 H1 H2
  have lines : ∀ (g g' : ℕ) (v : ℕ → ℕ → ℕ) (lo up : ℕ → ℝ) (R : ℕ → ℝ → Prop), (∀ i < 8, lo i ≤ up i ∧ ∀ y, R i y → lo i ≤ y ∧ y ≤ up i) →
      ∀ (f : ℕ → ℝ → ℝ × ℝ), (∀ (a : ℕ) y, f a y ∈ Sg → ∃ i : ℕ, i < 8 ∧ a = g + 1 + i ∧ R i (y * 16777216 - ((g' : ℝ) + 4) * 4194304)) →
      g + 9 ≤ 40 → ∃ cc : ℕ → ℝ, (∀ a : ℕ, a < 40 → ∃ l h : ℝ, l ≤ h ∧ (∀ y, f a y ∈ Sg → l ≤ y * 16777216 ∧ y * 16777216 ≤ h) ∧ cumR (v a) 40 h - cumR (v a) 40 l ≤ cc a) ∧
        ∑ a ∈ Finset.range 40, cc a = ∑ i ∈ Finset.range 8, (cumR (v (g + 1 + i)) 40 (((g' : ℝ) + 4) * 4194304 + up i) - cumR (v (g + 1 + i)) 40 (((g' : ℝ) + 4) * 4194304 + lo i)) := by
    intro g g' v lo up R hR f hfs hg
    refine ⟨fun a => if g + 1 ≤ a ∧ a < g + 9 then cumR (v a) 40 (((g' : ℝ) + 4) * 4194304 + up (a - (g + 1))) - cumR (v a) 40 (((g' : ℝ) + 4) * 4194304 + lo (a - (g + 1))) else 0,
      fun a _ => ?_, ?_⟩
    · by_cases c : g + 1 ≤ a ∧ a < g + 9
      · obtain ⟨b1, b2⟩ := hR (a - (g + 1)) (by omega)
        refine ⟨((g' : ℝ) + 4) * 4194304 + lo (a - (g + 1)), ((g' : ℝ) + 4) * 4194304 + up (a - (g + 1)), by linarith, fun y hy => ?_, ?_⟩
        · obtain ⟨i, _, e, hi⟩ := hfs a y hy
          rw [show i = a - (g + 1) by omega] at hi
          obtain ⟨c1, c2⟩ := b2 _ hi
          exact ⟨by linarith, by linarith⟩
        · simp only [c, and_self, ite_true]; exact le_rfl
      · refine ⟨0, 0, le_rfl, fun y hy => ?_, ?_⟩
        · obtain ⟨i, _, e, _⟩ := hfs a y hy; omega
        · simp only [c, ite_false, sub_self]; exact le_rfl
    · rw [window_sum _ g 8 (by omega) fun a _ h => by rw [ite_eq_right (by omega)]]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [ite_eq_left (by omega), show g + 1 + i - (g + 1) = i by omega]
  have index : ∀ (a g : ℕ), ((g : ℝ) + 1) / 4 < (a : ℝ) / 4 → (a : ℝ) / 4 < ((g : ℝ) + 8) / 4 → ∃ i : ℕ, i < 8 ∧ a = g + 1 + i := by
    intro a g h1 h2
    have h1 : g + 1 < a := by
      have : (g : ℝ) + 1 < a := by linarith
      exact_mod_cast this
    have h2 : a < g + 8 := by
      have : (a : ℝ) < g + 8 := by linarith
      exact_mod_cast this
    exact ⟨a - (g + 1), by omega, by omega⟩
  obtain ⟨cc, C1, C2⟩ := lines gx gy (M r).V lv uv P V1 (fun a y => ((a : ℝ) / 4, y)) (by
    intro a y hyy
    obtain ⟨b1, b2, _, _⟩ := ng' _ hyy
    obtain ⟨i, hi, e⟩ := index a gx b1 b2
    refine ⟨i, hi, e, cv i hi _ ((shift _).1 ?_)⟩
    convert hyy using 1
    ext <;> simp only [Prod.mk_add_mk]
    · rw [e]; push_cast; ring
    · ring) (by omega)
  obtain ⟨cd, D1, D2⟩ := lines gy gx (M r).H lh uh Q H1 (fun a x => (x, (a : ℝ) / 4)) (by
    intro a y hyy
    obtain ⟨_, _, b1, b2⟩ := ng' _ hyy
    obtain ⟨i, hi, e⟩ := index a gy b1 b2
    refine ⟨i, hi, e, ch i hi _ ((shift _).1 ?_)⟩
    convert hyy using 1
    ext <;> simp only [Prod.mk_add_mk]
    · ring
    · rw [e]; push_cast; ring) (by omega)
  -- areas
  obtain ⟨hl, hL⟩ := hT.limit r hr gx hx gy hy
  have vol1 : (volume S₀).toReal = 1 := by rw [hS₀, Layer.volume_openSq _ h1]; simp
  have tot := cells_total m0 f0 fun p hp => by
    obtain ⟨a, b⟩ := sq_near h1 hp
    rw [abs_lt] at a b
    simp only at a b
    exact ⟨by linarith [a.1], by linarith [a.2], by linarith [b.1], by linarith [b.2]⟩
  rw [vol1] at tot
  have area : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, ((M r).rho a b : ℝ) * (volume (Sg ∩ cellR a b)).toReal =
      ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7, ((M r).rho (gx + 1 + i) (gy + 1 + j) : ℝ) * (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal := by
    have z : ∀ a b : ℕ, (a < gx + 1 ∨ gx + 1 + 7 ≤ a) ∨ (b < gy + 1 ∨ gy + 1 + 7 ≤ b) → volume (Sg ∩ cellR a b) = 0 := by
      intro a b hab
      rw [show Sg ∩ cellR a b = ∅ from eq_empty_iff_forall_notMem.2 ?_, measure_empty]
      rintro p ⟨hp, ⟨p1, p2⟩, p3, p4⟩
      obtain ⟨b1, b2, b3, b4⟩ := ng' p hp
      rcases hab with (h | h) | (h | h)
      · have : (a : ℝ) + 1 ≤ gx + 1 := by exact_mod_cast h
        linarith
      · have : (gx : ℝ) + 1 + 7 ≤ a := by exact_mod_cast h
        linarith
      · have : (b : ℝ) + 1 ≤ gy + 1 := by exact_mod_cast h
        linarith
      · have : (gy : ℝ) + 1 + 7 ≤ b := by exact_mod_cast h
        linarith
    rw [window_sum2 (fun a b => ((M r).rho a b : ℝ) * (volume (Sg ∩ cellR a b)).toReal) gx gy 7 (by omega) (by omega)
      fun a b h => by rw [z a b h]; simp]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [volg]
  refine (gm_le hW mg fg cc cd _ C1 D1 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity), C2, D2, area]
  have E : (1 + (lim : ℝ) / (W * 16777216)) * (W * 16777216) = W * 16777216 + lim := by field_simp
  rw [E]
  have cellwise : 16777216 * ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7, ((M r).rho (gx + 1 + i) (gy + 1 + j) : ℝ) * (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal ≤
      l r gx gy * 16777216 + ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7,
        ((dig ((T.cells.getD j []).getD i (0, 0)).1 (idx r gx gy) : ℝ) * q j i - dig ((T.cells.getD j []).getD i (0, 0)).2 (idx r gx gy) * q' j i) := by
    have : (l r gx gy : ℝ) * 16777216 = ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range 7, (l r gx gy : ℝ) * 16777216 * (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal := by
      simp only [← Finset.mul_sum]; rw [tot, mul_one]
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hj := Finset.mem_range.1 hj
    have hi := Finset.mem_range.1 hi
    obtain ⟨u1, u2⟩ := hT.cell r hr gx hx gy hy j hj i hi
    obtain ⟨w1, w2⟩ := ha j hj i hi
    have fc : volume (S₀ ∩ cellR (13 + i) (13 + j)) ≠ ⊤ := ne_top_of_le_ne_top f0 (measure_mono inter_subset_left)
    have v1 : (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal ≤ (volume (Rp ∩ cellR (13 + i) (13 + j))).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top fp (measure_mono inter_subset_left)) (measure_mono (inter_subset_inter_left _ sp))
    have v2 : (volume (Rm ∩ cellR (13 + i) (13 + j))).toReal ≤ (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal :=
      ENNReal.toReal_mono fc (measure_mono (inter_subset_inter_left _ sm))
    have k1 : 16777216 * (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal ≤ q j i := by linarith
    have k2 : (q' j i : ℝ) ≤ 16777216 * (volume (S₀ ∩ cellR (13 + i) (13 + j))).toReal := by linarith
    rw [u1, u2]
    rcases le_total (l r gx gy) ((M r).rho (gx + 1 + i) (gy + 1 + j)) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
      have : (0 : ℝ) ≤ (M r).rho (gx + 1 + i) (gy + 1 + j) - l r gx gy := sub_nonneg.2 (Nat.cast_le.2 h)
      have := mul_le_mul_of_nonneg_left k1 this
      push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
      have : (0 : ℝ) ≤ l r gx gy - (M r).rho (gx + 1 + i) (gy + 1 + j) := sub_nonneg.2 (Nat.cast_le.2 h)
      have := mul_le_mul_of_nonneg_left k2 this
      push_cast; linarith
  have hd' := hd (idx r gx gy)
  rw [hL] at hf
  rw [hA0] at V2
  rw [V2] at H2
  unfold Acc.val at hf H2
  simp only at hf H2
  push_cast [Nat.cast_sub hl] at hf
  linarith

end SquareCover.Sound
