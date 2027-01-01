import SquareCover.Sound.AffPacks

/-! The measure of the box `[0,k]²`, `k ≥ 10`: near a corner it is the corner model, near a side the side model. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- One model is below another on what a square sees, after a shift by quarters. -/
theorem mass_le {E E' : PM} {W : ℕ} {S S' : Set (ℝ × ℝ)} (d e : ℤ) (mS : MeasurableSet S) (mS' : MeasurableSet S')
    (h : ∀ x y : ℝ, (x + (d : ℝ) / 4, y + (e : ℝ) / 4) ∈ S' ↔ (x, y) ∈ S)
    (hr : ∀ a b : ℤ, ∀ x ∈ quart a, ∀ y ∈ quart b, (x, y) ∈ S → E.rho a b ≤ E'.rho (a + d) (b + e))
    (hv : ∀ a b : ℤ, ∀ y ∈ quart b, ((a : ℝ) / 4, y) ∈ S → E.V a b ≤ E'.V (a + d) (b + e))
    (hh : ∀ a b : ℤ, ∀ x ∈ quart b, (x, (a : ℝ) / 4) ∈ S → E.H a b ≤ E'.H (a + e) (b + d)) :
    E.measure W S ≤ E'.measure W S' := by
  rw [E.measure_apply W mS, E'.measure_apply W mS']
  have sh : ∀ (t : ℝ) (A : Set ℝ), volume ((fun x => x + t) ⁻¹' A) = volume A := fun t A => measure_preimage_add_right volume t A
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [← ((Equiv.addRight d).prodCongr (Equiv.addRight e)).tsum_eq fun p : ℤ × ℤ => ((E'.rho p.1 p.2 : ENNReal) / W) * volume (S' ∩ quart p.1 ×ˢ quart p.2)]
    refine ENNReal.tsum_le_tsum fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : volume (S' ∩ quart (p.1 + d) ×ˢ quart (p.2 + e)) = volume (S ∩ quart p.1 ×ˢ quart p.2) := by
      rw [← measure_preimage_add_right volume (((d : ℝ) / 4, (e : ℝ) / 4) : ℝ × ℝ) (S' ∩ _)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, mem_prod, Prod.fst_add, Prod.snd_add, quart_shift]
      exact and_congr_left fun _ => h q.1 q.2
    rw [e1]
    by_cases g : (S ∩ quart p.1 ×ˢ quart p.2).Nonempty
    · obtain ⟨q, q1, q2, q3⟩ := g
      have := hr p.1 p.2 q.1 q2 q.2 q3 q1
      gcongr
    · rw [not_nonempty_iff_eq_empty.1 g]; simp
  · rw [← ((Equiv.addRight d).prodCongr (Equiv.addRight e)).tsum_eq fun p : ℤ × ℤ => ((E'.V p.1 p.2 : ENNReal) / W) * lv S' p.1 p.2]
    refine ENNReal.tsum_le_tsum fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : lv S' (p.1 + d) (p.2 + e) = lv S p.1 p.2 := by
      unfold lv
      rw [← sh ((e : ℝ) / 4)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, quart_shift]
      refine and_congr_left fun _ => ?_
      rw [← h]; push_cast; rw [add_div]
    rw [e1]
    by_cases g : ((fun y : ℝ => ((p.1 : ℝ) / 4, y)) ⁻¹' S ∩ quart p.2).Nonempty
    · obtain ⟨q, q1, q2⟩ := g
      have := hv p.1 p.2 q q2 q1
      gcongr
    · unfold lv; rw [not_nonempty_iff_eq_empty.1 g]; simp
  · rw [← ((Equiv.addRight e).prodCongr (Equiv.addRight d)).tsum_eq fun p : ℤ × ℤ => ((E'.H p.1 p.2 : ENNReal) / W) * lh S' p.1 p.2]
    refine ENNReal.tsum_le_tsum fun p => ?_
    simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight]
    have e1 : lh S' (p.1 + e) (p.2 + d) = lh S p.1 p.2 := by
      unfold lh
      rw [← sh ((d : ℝ) / 4)]
      congr 1; ext q
      simp only [mem_preimage, mem_inter_iff, quart_shift]
      refine and_congr_left fun _ => ?_
      rw [← h]; push_cast; rw [add_div]
    rw [e1]
    by_cases g : ((fun x : ℝ => (x, (p.1 : ℝ) / 4)) ⁻¹' S ∩ quart p.2).Nonempty
    · obtain ⟨q, q1, q2⟩ := g
      have := hh p.1 p.2 q q2 q1
      gcongr
    · unfold lh; rw [not_nonempty_iff_eq_empty.1 g]; simp


/-- Distance of a cell, resp. of a line, from the nearer side of `[0, n/4]`. -/
def fo (n a : ℤ) : ℤ := if 2 * a < n then a else n - 1 - a
def fl (n a : ℤ) : ℤ := if 2 * a ≤ n then a else n - a

/-- The measure of the box, `n = 4 k`. -/
def boxM (n : ℤ) : PM := ⟨fun a b => cornerM.rho (fo n a) (fo n b), fun a b => cornerM.V (fl n a) (fo n b), fun a b => cornerM.H (fl n a) (fo n b)⟩

theorem boxM_swap (n : ℤ) : (boxM n).swap = boxM n := by
  ext a b
  · show cornerM.swap.rho (fo n a) (fo n b) = cornerM.rho (fo n a) (fo n b)
    rw [cornerM_swap]
  · rfl
  · rfl

theorem boxM_flip {n : ℤ} (hn : n % 4 = 0) : (boxM n).flip n = boxM n := by
  have e1 : ∀ a, fo n (n - 1 - a) = fo n a := fun a => by unfold fo; split_ifs <;> omega
  have e2 : ∀ a, fl n (n - a) = fl n a := fun a => by unfold fl; split_ifs <;> omega
  ext a b
  · show cornerM.rho (fo n (n - 1 - a)) (fo n b) = _; rw [e1]; rfl
  · show cornerM.V (fl n (n - a)) (fo n b) = _; rw [e2]; rfl
  · show cornerM.H (fl n a) (fo n (n - 1 - b)) = _; rw [e1]; rfl

def clz (i : ℤ) : Prop := i % 4 = 0 ∨ i % 4 = 3

theorem corner_rho {a a' b b' : ℤ} (ha : a = a' ∨ 16 ≤ a ∧ 16 ≤ a') (hb : b = b' ∨ 16 ≤ b ∧ 16 ≤ b') : cornerM.rho a b = cornerM.rho a' b' := by
  show (if 0 ≤ a ∧ 0 ≤ b then cr a.toNat b.toNat else 0) = if 0 ≤ a' ∧ 0 ≤ b' then cr a'.toNat b'.toNat else 0
  by_cases h : 0 ≤ a ∧ 0 ≤ b
  · rw [ite_eq_left h, ite_eq_left (by omega), cr_far (i := a.toNat) (i' := a'.toNat) (by omega), cr_far' (j := b.toNat) (j' := b'.toNat) (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem corner_H {j j' i i' : ℤ} (hj : j = j' ∨ 16 ≤ j ∧ 16 ≤ j' ∧ (j % 4 = 0 ↔ j' % 4 = 0)) (hi : i = i' ∨ 16 ≤ i ∧ 16 ≤ i' ∧ (clz i ↔ clz i')) :
    cornerM.H j i = cornerM.H j' i' := by
  show (if 0 ≤ j ∧ 0 ≤ i then cl j.toNat i.toNat else 0) = if 0 ≤ j' ∧ 0 ≤ i' then cl j'.toNat i'.toNat else 0
  by_cases h : 0 ≤ j ∧ 0 ≤ i
  · rw [ite_eq_left h, ite_eq_left (by omega), cl_far (i := i.toNat) (i' := i'.toNat) (j := j.toNat) (j' := j'.toNat)]
    · unfold clz at hi; unfold cls; omega
    · omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem sr_top {j : ℕ} (h : 12 ≤ j) : sr j = 10000 := by unfold sr; rw [cond_ble_pos h]
theorem sh_top {j : ℕ} (m : ℕ) (h : 12 ≤ j) : sh j m = 0 := by unfold sh; rw [cond_ble_pos h]
theorem sv_top {j : ℕ} (h : 12 ≤ j) : sv j = 0 := by unfold sv; rw [cond_ble_pos h]
theorem cr_side {i j : ℕ} (h : 16 ≤ i) : cr i j = sr j := by unfold cr; rw [cond_ble_pos h]
theorem cr_top {i j : ℕ} (hi : 12 ≤ i) (hj : 12 ≤ j) (h : 16 ≤ i ∨ 16 ≤ j) : cr i j = 10000 := by
  rcases h with h | h
  · rw [cr_side h, sr_top hj]
  · rw [cr_symm, cr_side h, sr_top hi]
theorem cl_top {i j : ℕ} (hi : 12 ≤ i) (hj : 12 ≤ j) (h : 16 ≤ i ∨ 16 ≤ j) : cl j i = 0 := by
  rw [cl_eq]; split_ifs
  · exact sh_top _ hj
  · exact sv_top hi
  · rfl
  · omega

theorem corner_rho_nn {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cornerM.rho a b = cr a.toNat b.toNat := ite_eq_left ⟨ha, hb⟩
theorem corner_H_nn {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : cornerM.H a b = cl a.toNat b.toNat := ite_eq_left ⟨ha, hb⟩
theorem corner_rho_neg {a b : ℤ} (h : a < 0 ∨ b < 0) : cornerM.rho a b = 0 := ite_eq_right (by omega)
theorem corner_H_neg {a b : ℤ} (h : a < 0 ∨ b < 0) : cornerM.H a b = 0 := ite_eq_right (by omega)

/-- Two points of a unit square. -/
theorem sq_two {z p q : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s) :
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < 2 := by
  have a := sq_reach h1 hp
  have b := sq_reach h1 hq
  nlinarith [sq_nonneg (p.1 - z.1 + (q.1 - z.1)), sq_nonneg (p.2 - z.2 + (q.2 - z.2))]

theorem lt_of_int {a b : ℤ} {x y : ℝ} (h1 : (a : ℝ) ≤ x) (h2 : x < y) (h3 : y ≤ b) : a < b := by
  have : (a : ℝ) < b := by linarith
  exact_mod_cast this

/-- **Near the corner patch the box measure is the corner model.** -/
theorem corner_local {n : ℤ} (hn : n % 4 = 0) (hn' : 40 ≤ n) (W : ℕ) {z p : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hp : p ∈ openSq 1 z c s)
    (h2 : p.1 ≤ 4) (h3 : p.2 ≤ 4) : (boxM n).measure W (openSq 1 z c s) = cornerM.measure W (openSq 1 z c s) := by
  have near : ∀ q ∈ openSq 1 z c s, q.1 < 5.4144 ∧ q.2 < 5.4144 := fun q hq => by
    have := sq_two h1 hq hp
    constructor
    · by_contra g; push Not at g; nlinarith [sq_nonneg (q.2 - p.2)]
    · by_contra g; push Not at g; nlinarith [sq_nonneg (q.1 - p.1)]
  have ub : ∀ {a : ℤ} {x : ℝ}, x ∈ quart a → x < 5.4144 → a ≤ 21 := fun {a x} hx h => by
    have := lt_of_int (a := a) (b := 22) (x := 4 * x) (y := 21.7) (by linarith [hx.1]) (by linarith) (by norm_num)
    omega
  have ul : ∀ {a : ℤ}, (a : ℝ) / 4 < 5.4144 → a ≤ 21 := fun {a} h => by
    have := lt_of_int (a := a) (b := 22) (x := a) (y := 21.7) le_rfl (by linarith) (by norm_num)
    omega
  have fc : ∀ a, a ≤ 21 → (fo n a = a ∨ 16 ≤ fo n a ∧ 16 ≤ a) ∧ (fo n a = a ∨ 16 ≤ fo n a ∧ 16 ≤ a ∧ (clz (fo n a) ↔ clz a)) ∧
      (fl n a = a ∨ 16 ≤ fl n a ∧ 16 ≤ a ∧ (fl n a % 4 = 0 ↔ a % 4 = 0)) := fun a ha => by
    unfold fo fl clz; split_ifs <;> omega
  refine mass_congr 0 0 (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => by simp) (fun a b x hx y hy hq => ?_) (fun a b y hy hq => ?_) fun a b x hx hq => ?_
  · obtain ⟨g1, g2⟩ := near _ hq
    simp only [add_zero]
    exact corner_rho (fc a (ub hx g1)).1 (fc b (ub hy g2)).1
  · obtain ⟨g1, g2⟩ := near _ hq
    simp only [add_zero]
    exact corner_H (fc a (ul g1)).2.2 (fc b (ub hy g2)).2.1
  · obtain ⟨g1, g2⟩ := near _ hq
    simp only [add_zero]
    exact corner_H (fc a (ul g2)).2.2 (fc b (ub hx g1)).2.1

/-- A point of the box is in a corner patch. -/
def InPatch (k : ℝ) (p : ℝ × ℝ) : Prop := (0 ≤ p.1 ∧ p.1 ≤ 4 ∨ k - 4 ≤ p.1 ∧ p.1 ≤ k) ∧ (0 ≤ p.2 ∧ p.2 ≤ 4 ∨ k - 4 ≤ p.2 ∧ p.2 ≤ k)

/-- **Near a side the box measure is the side model.** -/
theorem side_local {n : ℤ} (hn : n % 4 = 0) (hn' : 40 ≤ n) (W : ℕ) {z p : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hp : p ∈ openSq 1 z c s)
    (hd : ∀ q ∈ openSq 1 z c s, ¬ InPatch ((n : ℝ) / 4) q) (h2 : 0 ≤ p.1 ∧ p.1 ≤ (n : ℝ) / 4) (h3 : 0 ≤ p.2 ∧ p.2 < 3) :
    (boxM n).measure W (openSq 1 z c s) = sideM.measure W (openSq 1 z c s) := by
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast hn'
  have px : 4 < p.1 ∧ p.1 < (n : ℝ) / 4 - 4 := by
    have := hd p hp
    unfold InPatch at this
    constructor
    · by_contra g; push Not at g; exact this ⟨.inl ⟨h2.1, g⟩, .inl ⟨h3.1, by linarith⟩⟩
    · by_contra g; push Not at g; exact this ⟨.inr ⟨g, h2.2⟩, .inl ⟨h3.1, by linarith⟩⟩
  -- where the points of the square are
  have loc : ∀ q ∈ openSq 1 z c s, 2.5 < q.1 ∧ q.1 < (n : ℝ) / 4 - 2.5 ∧ q.2 < 4.4143 ∧ (0 ≤ q.2 → q.2 ≤ 4 → 4 < q.1 ∧ q.1 < (n : ℝ) / 4 - 4) ∧
      (4 < q.2 → 3 < q.1 ∧ q.1 < (n : ℝ) / 4 - 3) := fun q hq => by
    have d := sq_two h1 hq hp
    have a1 : 2.5 < q.1 := by by_contra g; push Not at g; nlinarith [sq_nonneg (q.2 - p.2)]
    have a2 : q.1 < (n : ℝ) / 4 - 2.5 := by by_contra g; push Not at g; nlinarith [sq_nonneg (q.2 - p.2)]
    refine ⟨a1, a2, by by_contra g; push Not at g; nlinarith [sq_nonneg (q.1 - p.1)], fun g1 g2 => ⟨?_, ?_⟩, fun g => ⟨?_, ?_⟩⟩
    · by_contra g; push Not at g; exact hd q hq ⟨.inl ⟨by linarith, g⟩, .inl ⟨g1, g2⟩⟩
    · by_contra g; push Not at g; exact hd q hq ⟨.inr ⟨g, by linarith⟩, .inl ⟨g1, g2⟩⟩
    · by_contra g'; push Not at g'; nlinarith
    · by_contra g'; push Not at g'; nlinarith
  have lo : ∀ {a : ℤ} {x : ℝ} (m : ℤ), x ∈ quart a → (m : ℝ) / 4 < x → m ≤ a := fun {a x} m hx h => by
    have := lt_of_int (a := m) (b := a + 1) (x := m) (y := 4 * x) le_rfl (by linarith) (by push_cast; linarith [hx.2]); omega
  have up : ∀ {a : ℤ} {x : ℝ} (m : ℤ), x ∈ quart a → x < (m : ℝ) / 4 → a < m := fun {a x} m hx h =>
    lt_of_int (a := a) (b := m) (x := 4 * x) (y := m) (by linarith [hx.1]) (by linarith) le_rfl
  have ll : ∀ {a : ℤ} (m : ℤ), (m : ℝ) / 4 < (a : ℝ) / 4 → m < a := fun {a} m h => lt_of_int (a := m) (b := a) (x := m) (y := a) le_rfl (by linarith) le_rfl
  have cells : ∀ a b : ℤ, ∀ x ∈ quart a, ∀ y ∈ quart b, (x, y) ∈ openSq 1 z c s →
      b ≤ 17 ∧ 10 ≤ a ∧ a ≤ n - 11 ∧ (0 ≤ b → b ≤ 15 → 16 ≤ a ∧ a ≤ n - 17) ∧ (16 ≤ b → 12 ≤ a ∧ a ≤ n - 13) := by
    intro a b x hx y hy hq
    obtain ⟨g1, g2, g3, g4, g5⟩ := loc _ hq
    simp only at g1 g2 g3 g4 g5
    have b1 := up 18 hy (by push_cast; linarith)
    have b2 := lo 10 hx (by push_cast; linarith)
    have b3 := up (n - 10) hx (by push_cast; linarith)
    refine ⟨by omega, b2, by omega, fun q1 q2 => ?_, fun q1 => ?_⟩
    · have q1' : (0 : ℝ) ≤ b := by exact_mod_cast q1
      have q2' : (b : ℝ) ≤ 15 := by exact_mod_cast q2
      obtain ⟨e1, e2⟩ := g4 (by linarith [hy.1]) (by linarith [hy.2])
      have := lo 16 hx (by push_cast; linarith); have := up (n - 16) hx (by push_cast; linarith); omega
    · have q1' : (16 : ℝ) ≤ b := by exact_mod_cast q1
      obtain ⟨e1, e2⟩ := g5 (by linarith [hy.1])
      have := lo 12 hx (by push_cast; linarith); have := up (n - 12) hx (by push_cast; linarith); omega
  refine mass_congr 0 0 (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => by simp) (fun a b x hx y hy hq => ?_) (fun a b y hy hq => ?_) fun a b x hx hq => ?_
  · obtain ⟨g1, g2, g3, g4, g5⟩ := cells a b x hx y hy hq
    simp only [add_zero]
    show cornerM.rho (fo n a) (fo n b) = if 0 ≤ b then sr b.toNat else 0
    have eb : fo n b = b := by unfold fo; split_ifs <;> omega
    rw [eb]
    split_ifs with h
    · rcases le_or_gt b 15 with q | q
      · have := g4 h q
        have fa : 16 ≤ fo n a := by unfold fo; split_ifs <;> omega
        rw [corner_rho_nn (by omega) h, cr_side (by omega)]
      · have := g5 (by omega)
        have fa : 12 ≤ fo n a := by unfold fo; split_ifs <;> omega
        rw [corner_rho_nn (by omega) h, cr_top (by omega) (by omega) (.inr (by omega)), sr_top (by omega)]
    · exact corner_rho_neg (.inr (by omega))
  · obtain ⟨g1, g2, g3, g4, g5⟩ := loc _ hq
    simp only at g1 g2 g3 g4 g5
    have b1 := up 18 hy (by push_cast; linarith)
    simp only [add_zero]
    show cornerM.H (fl n a) (fo n b) = if a % 4 = 0 ∧ 0 ≤ b then sv b.toNat else 0
    have eb : fo n b = b := by unfold fo; split_ifs <;> omega
    rw [eb]
    rcases lt_or_ge b 0 with q | q
    · rw [corner_H_neg (.inr q), ite_eq_right (by omega)]
    rcases le_or_gt b 15 with q' | q'
    · have q1' : (0 : ℝ) ≤ b := by exact_mod_cast q
      have q2' : (b : ℝ) ≤ 15 := by exact_mod_cast q'
      obtain ⟨e1, e2⟩ := g4 (by linarith [hy.1]) (by linarith [hy.2])
      have c1 := ll (a := a) 16 (by push_cast; linarith)
      have c2 : a < n - 16 := lt_of_int (x := a) (y := n - 16) le_rfl (by linarith) (by push_cast; linarith)
      have fa : 16 ≤ fl n a ∧ (fl n a % 4 = 0 ↔ a % 4 = 0) := by unfold fl; split_ifs <;> omega
      rw [corner_H_nn (by omega) q, cl_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
      split_ifs <;> first | rfl | omega
    · have q1' : (16 : ℝ) ≤ b := by exact_mod_cast (show (16 : ℤ) ≤ b by omega)
      obtain ⟨e1, e2⟩ := g5 (by linarith [hy.1])
      have c1 := ll (a := a) 12 (by push_cast; linarith)
      have c2 : a < n - 12 := lt_of_int (x := a) (y := n - 12) le_rfl (by linarith) (by push_cast; linarith)
      have fa : 12 ≤ fl n a := by unfold fl; split_ifs <;> omega
      rw [corner_H_nn (by omega) q, cl_top (by omega) (by omega) (.inl (by omega)), sv_top (by omega)]
      split_ifs <;> rfl
  · obtain ⟨g1, g2, g3, g4, g5⟩ := loc _ hq
    simp only at g1 g2 g3 g4 g5
    simp only [add_zero]
    show cornerM.H (fl n a) (fo n b) = if 0 ≤ a then sh a.toNat (b % 4).toNat else 0
    have a1 : a < 18 := lt_of_int (x := a) (y := 17.7) le_rfl (by linarith) (by norm_num)
    have ea : fl n a = a := by unfold fl; split_ifs <;> omega
    rw [ea]
    split_ifs with h
    · have h' : (0 : ℝ) ≤ a := by exact_mod_cast h
      rcases le_or_gt a 16 with q | q
      · have q' : (a : ℝ) ≤ 16 := by exact_mod_cast q
        obtain ⟨e1, e2⟩ := g4 (by linarith) (by linarith)
        have := lo 16 hx (by push_cast; linarith); have := up (n - 16) hx (by push_cast; linarith)
        have fb : 16 ≤ fo n b ∧ (clz (fo n b) ↔ clz b) := by unfold fo clz; split_ifs <;> omega
        rw [corner_H_nn h (by omega), cl_eq, ite_eq_left (by omega)]
        refine sh_cls ?_
        have := fb.2; unfold clz at this; omega
      · have q' : (17 : ℝ) ≤ a := by exact_mod_cast q
        obtain ⟨e1, e2⟩ := g5 (by linarith)
        have := lo 12 hx (by push_cast; linarith); have := up (n - 12) hx (by push_cast; linarith)
        have fb : 12 ≤ fo n b := by unfold fo; split_ifs <;> omega
        rw [corner_H_nn h (by omega), cl_top (by omega) (by omega) (.inr (by omega)), sh_top _ (by omega)]
    · exact corner_H_neg (.inl (by omega))

/-- **Away from the layer the mass is at most the area** (compared with a square high above a side). -/
theorem inner_local {n : ℤ} (hn : n % 4 = 0) (hn' : 40 ≤ n) (W : ℕ) {z : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1)
    (hd : ∀ q ∈ openSq 1 z c s, ¬ InPatch ((n : ℝ) / 4) q)
    (hi : ∀ q ∈ openSq 1 z c s, 0 ≤ q.1 → q.1 ≤ (n : ℝ) / 4 → 0 ≤ q.2 → q.2 ≤ (n : ℝ) / 4 → 3 ≤ q.1 ∧ q.1 ≤ (n : ℝ) / 4 - 3 ∧ 3 ≤ q.2 ∧ q.2 ≤ (n : ℝ) / 4 - 3) :
    (boxM n).measure W (openSq 1 z c s) ≤ sideM.measure W (openSq 1 (z.1, z.2 + ((20 - ⌊4 * z.2⌋ : ℤ) : ℝ) / 4) c s) := by
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast hn'
  have lo : ∀ {a : ℤ} {x : ℝ} (m : ℤ), x ∈ quart a → (m : ℝ) / 4 ≤ x → m ≤ a := fun {a x} m hx h => by
    have := lt_of_int (a := m) (b := a + 1) (x := 4 * x) (y := a + 1) (by linarith) (by linarith [hx.2]) (by push_cast; linarith); omega
  have up : ∀ {a : ℤ} {x : ℝ} (m : ℤ), x ∈ quart a → x ≤ (m : ℝ) / 4 → a < m := fun {a x} m hx h =>
    lt_of_int (a := a) (b := m) (x := a) (y := 4 * x) le_rfl (by linarith [hx.1]) (by linarith)
  -- cells and lines of the box that the square meets
  have key1 : ∀ {a : ℤ} {x : ℝ}, x ∈ quart a → 0 ≤ fo n a → 0 < x ∧ x < (n : ℝ) / 4 := fun {a x} hx h => by
    have h0 : 0 ≤ a ∧ a ≤ n - 1 := by unfold fo at h; split_ifs at h <;> omega
    have a0 : (0 : ℝ) ≤ a := by exact_mod_cast h0.1
    have a1 : (a : ℝ) ≤ n - 1 := by exact_mod_cast h0.2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have key2 : ∀ {a : ℤ}, 0 ≤ fl n a → 0 ≤ (a : ℝ) / 4 ∧ (a : ℝ) / 4 ≤ (n : ℝ) / 4 := fun {a} h => by
    have h0 : 0 ≤ a ∧ a ≤ n := by unfold fl at h; split_ifs at h <;> omega
    have a0 : (0 : ℝ) ≤ a := by exact_mod_cast h0.1
    have a1 : (a : ℝ) ≤ n := by exact_mod_cast h0.2
    exact ⟨by linarith, by linarith⟩
  have f12 : ∀ {a : ℤ} {x : ℝ}, x ∈ quart a → 3 ≤ x → x ≤ (n : ℝ) / 4 - 3 → 12 ≤ fo n a := fun {a x} hx h1 h2 => by
    have := lo 12 hx (by push_cast; linarith); have := up (n - 12) hx (by push_cast; linarith)
    unfold fo; split_ifs <;> omega
  have g12 : ∀ {a : ℤ}, 3 ≤ (a : ℝ) / 4 → (a : ℝ) / 4 ≤ (n : ℝ) / 4 - 3 → 12 ≤ fl n a := fun {a} h1 h2 => by
    have a0 : (12 : ℝ) ≤ a := by linarith
    have a1 : (a : ℝ) ≤ ((n - 12 : ℤ) : ℝ) := by push_cast; linarith
    have a0 : 12 ≤ a := by exact_mod_cast a0
    have a1 : a ≤ n - 12 := by exact_mod_cast a1
    unfold fl; split_ifs <;> omega
  have p1 : ∀ {a : ℤ} {x : ℝ}, x ∈ quart a → 0 ≤ fo n a → fo n a < 16 → 0 ≤ x ∧ x ≤ 4 ∨ (n : ℝ) / 4 - 4 ≤ x ∧ x ≤ (n : ℝ) / 4 := fun {a x} hx h h' => by
    have k := key1 hx h
    unfold fo at h'; split_ifs at h' with q
    · have : (a : ℝ) ≤ 15 := by exact_mod_cast (show a ≤ 15 by omega)
      exact .inl ⟨k.1.le, by linarith [hx.2]⟩
    · have : ((n - 16 : ℤ) : ℝ) ≤ a := by exact_mod_cast (show n - 16 ≤ a by omega)
      push_cast at this
      exact .inr ⟨by linarith [hx.1], k.2.le⟩
  have p2 : ∀ {a : ℤ}, 0 ≤ fl n a → fl n a < 16 → 0 ≤ (a : ℝ) / 4 ∧ (a : ℝ) / 4 ≤ 4 ∨ (n : ℝ) / 4 - 4 ≤ (a : ℝ) / 4 ∧ (a : ℝ) / 4 ≤ (n : ℝ) / 4 := fun {a} h h' => by
    have k := key2 h
    unfold fl at h'; split_ifs at h' with q
    · have : (a : ℝ) ≤ 15 := by exact_mod_cast (show a ≤ 15 by omega)
      exact .inl ⟨k.1, by linarith⟩
    · have : ((n - 16 : ℤ) : ℝ) ≤ a := by exact_mod_cast (show n - 16 ≤ a by omega)
      push_cast at this
      exact .inr ⟨by linarith, k.2⟩
  refine mass_le 0 (20 - ⌊4 * z.2⌋) (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => ?_) (fun a b x hx y hy hq => ?_) (fun a b y hy hq => ?_) fun a b x hx hq => ?_
  · have e1 : uc (z.1, z.2 + ((20 - ⌊4 * z.2⌋ : ℤ) : ℝ) / 4) c s (x + ((0 : ℤ) : ℝ) / 4, y + ((20 - ⌊4 * z.2⌋ : ℤ) : ℝ) / 4) = uc z c s (x, y) := by unfold uc; push_cast; ring
    have e2 : vc (z.1, z.2 + ((20 - ⌊4 * z.2⌋ : ℤ) : ℝ) / 4) c s (x + ((0 : ℤ) : ℝ) / 4, y + ((20 - ⌊4 * z.2⌋ : ℤ) : ℝ) / 4) = vc z c s (x, y) := by unfold vc; push_cast; ring
    simp only [openSq, mem_ofPred_eq, e1, e2]
  · show cornerM.rho (fo n a) (fo n b) ≤ if 0 ≤ b + (20 - ⌊4 * z.2⌋) then sr (b + (20 - ⌊4 * z.2⌋)).toNat else 0
    have hb : 12 ≤ b + (20 - ⌊4 * z.2⌋) := by
      have r := sq_reach h1 hq
      simp only at r
      have r : z.2 - 0.75 < y := by by_contra g; push Not at g; nlinarith [sq_nonneg (x - z.1)]
      have f := Int.floor_le (4 * z.2)
      have := lt_of_int (a := ⌊4 * z.2⌋ - 3) (b := b + 1) (x := 4 * z.2 - 3) (y := b + 1) (by push_cast; linarith) (by linarith [hy.2]) (by push_cast; linarith)
      omega
    rw [ite_eq_left (by omega), sr_top (by omega)]
    rcases lt_or_ge (fo n a) 0 with q | qa
    · rw [corner_rho_neg (.inl q)]; exact Nat.zero_le _
    rcases lt_or_ge (fo n b) 0 with q | qb
    · rw [corner_rho_neg (.inr q)]; exact Nat.zero_le _
    have k1 := key1 hx qa
    have k2 := key1 hy qb
    obtain ⟨i1, i2, i3, i4⟩ := hi _ hq k1.1.le k1.2.le k2.1.le k2.2.le
    have u1 := f12 hx i1 i2
    have u2 := f12 hy i3 i4
    rw [corner_rho_nn qa qb, cr_top (by omega) (by omega)]
    by_contra g
    push Not at g
    exact hd _ hq ⟨p1 hx qa (by omega), p1 hy qb (by omega)⟩
  · show cornerM.H (fl n a) (fo n b) ≤ _
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rcases lt_or_ge (fl n a) 0 with q | qa
    · exact corner_H_neg (.inl q)
    rcases lt_or_ge (fo n b) 0 with q | qb
    · exact corner_H_neg (.inr q)
    have k1 := key2 qa
    have k2 := key1 hy qb
    obtain ⟨i1, i2, i3, i4⟩ := hi _ hq k1.1 k1.2 k2.1.le k2.2.le
    have u1 := g12 i1 i2
    have u2 := f12 hy i3 i4
    rw [corner_H_nn qa qb, cl_top (by omega) (by omega)]
    by_contra g
    push Not at g
    exact hd _ hq ⟨p2 qa (by omega), p1 hy qb (by omega)⟩
  · show cornerM.H (fl n a) (fo n b) ≤ _
    refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    rcases lt_or_ge (fl n a) 0 with q | qa
    · exact corner_H_neg (.inl q)
    rcases lt_or_ge (fo n b) 0 with q | qb
    · exact corner_H_neg (.inr q)
    have k1 := key2 qa
    have k2 := key1 hx qb
    obtain ⟨i1, i2, i3, i4⟩ := hi _ hq k2.1.le k2.2.le k1.1 k1.2
    have u1 := g12 i3 i4
    have u2 := f12 hx i1 i2
    rw [corner_H_nn qa qb, cl_top (by omega) (by omega)]
    by_contra g
    push Not at g
    exact hd _ hq ⟨p1 hx qb (by omega), p2 qa (by omega)⟩

end SquareCover.Sound
