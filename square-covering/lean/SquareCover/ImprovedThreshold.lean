/-
  Improved threshold `K(c)`: the new ingredients of Theorem A′, independent of the Lean4Human files.

  The argument is theirs (local tilt estimate, rows and columns, grid lines).  What changes:
  * the 97 fixed segments become the midlines of the gaps left by the corners (`exists_gaps`);
  * the number of corners is bounded with the real strip (`corner_count_one`, `corner_count_two`);
  * the window is `3/2` instead of `3`, so it covers `16` cells instead of `81` (`window_count`);
  * the grid-line loss is `2√2 - 2` instead of `2` (`secant_sharp`).
  `threshold_one`, `threshold_two`: the resulting contradiction for `c = 1`, `k ≥ 171782651`
  and `c = 2`, `k ≥ 819712022`.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace SquareCover.Improved

/-! ### 1. Gaps -/

/-- `(u, g)`: midpoint and length of a gap. The gaps lie in `[a,b]`, keep the distance `g/2` from
every point of `T`, do not overlap, have total length `b - a`, and there are at most `|T| + 1`. -/
theorem exists_gaps (T : Finset ℝ) : ∀ a b : ℝ, a ≤ b → ∃ l : List (ℝ × ℝ),
    (∀ p ∈ l, 0 ≤ p.2 ∧ a ≤ p.1 - p.2 / 2 ∧ p.1 + p.2 / 2 ≤ b) ∧
    (∀ p ∈ l, ∀ t ∈ T, p.2 / 2 ≤ |t - p.1|) ∧
    l.Pairwise (fun p q => p.1 + p.2 / 2 ≤ q.1 - q.2 / 2) ∧
    (l.map Prod.snd).sum = b - a ∧ l.length ≤ T.card + 1 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  intro a b hab
  by_cases h : ∃ t ∈ T, a < t ∧ t < b
  · obtain ⟨t, ht, hat, htb⟩ := h
    have s1 : T.filter (· < t) ⊂ T :=
      Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩
    have s2 : T.filter (t < ·) ⊂ T :=
      Finset.filter_ssubset.2 ⟨t, ht, lt_irrefl t⟩
    obtain ⟨l1, a1, b1, c1, d1, e1⟩ := ih _ s1 a t hat.le
    obtain ⟨l2, a2, b2, c2, d2, e2⟩ := ih _ s2 t b htb.le
    refine ⟨l1 ++ l2, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨x, y, z⟩ := a1 p hp; exact ⟨x, y, z.trans htb.le⟩
      · obtain ⟨x, y, z⟩ := a2 p hp; exact ⟨x, hat.le.trans y, z⟩
    · intro p hp t' ht'
      rcases List.mem_append.1 hp with hp | hp
      · by_cases h' : t' < t
        · exact b1 p hp t' (Finset.mem_filter.2 ⟨ht', h'⟩)
        · obtain ⟨x, y, z⟩ := a1 p hp
          exact le_trans (by linarith [not_lt.1 h']) (le_abs_self _)
      · by_cases h' : t < t'
        · exact b2 p hp t' (Finset.mem_filter.2 ⟨ht', h'⟩)
        · obtain ⟨x, y, z⟩ := a2 p hp
          exact le_trans (by linarith [not_lt.1 h']) (neg_le_abs _)
    · refine List.pairwise_append.2 ⟨c1, c2, fun p hp q hq => ?_⟩
      exact (a1 p hp).2.2.trans (a2 q hq).2.1
    · rw [List.map_append, List.sum_append, d1, d2]; ring
    · have hd : Disjoint (T.filter (· < t)) (T.filter (t < ·)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
      have hs : (T.filter (· < t)) ∪ (T.filter (t < ·)) ⊆ T.erase t := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx <;>
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
        · exact Finset.mem_erase.2 ⟨h2.ne, h1⟩
        · exact Finset.mem_erase.2 ⟨h2.ne', h1⟩
      have hc := Finset.card_le_card hs
      rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem ht] at hc
      have := Finset.card_pos.2 ⟨t, ht⟩
      rw [List.length_append]; omega
  · push Not at h
    refine ⟨[((a + b) / 2, b - a)], ?_, ?_, List.pairwise_singleton _ _, by simp, by simp⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨by linarith, by linarith, by linarith⟩
    · simp only [List.mem_singleton, forall_eq]
      intro t ht
      by_cases h1 : a < t
      · exact le_trans (by linarith [h t ht h1]) (le_abs_self _)
      · exact le_trans (by linarith [not_lt.1 h1]) (neg_le_abs _)

theorem sq_sum_le (l : List ℝ) : l.sum ^ 2 ≤ l.length * (l.map (· ^ 2)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ (l.map (· ^ 2)).sum := by
      apply List.sum_nonneg; intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; positivity
    rcases Nat.eq_zero_or_pos l.length with h | h
    · rw [List.length_eq_zero_iff] at h; subst h; simp
    · have hn : (0 : ℝ) < l.length := by exact_mod_cast h
      -- 2 a s ≤ n a² + s² / n
      have h1 : 2 * a * l.sum ≤ l.length * a ^ 2 + (l.map (· ^ 2)).sum := by
        have h2 : l.sum ^ 2 / l.length ≤ (l.map (· ^ 2)).sum := by
          rw [div_le_iff₀ hn]; linarith
        have h3 : 0 ≤ (l.length * a - l.sum) ^ 2 / l.length := by positivity
        have h4 : (l.length * a - l.sum) ^ 2 / l.length
            = l.length * a ^ 2 - 2 * a * l.sum + l.sum ^ 2 / l.length := by field_simp; ring
        linarith
      nlinarith

/-- With at most `n` corners in the strip `|u| < 0.49`, the charges `g²/16` of the gaps add up to
at least `0.98² / (16 (n + 1))`. -/
theorem gap_charge (T : Finset ℝ) (n : ℕ) (hT : T.card ≤ n) : ∃ l : List (ℝ × ℝ),
    (∀ p ∈ l, 0 ≤ p.2 ∧ -(49 / 100) ≤ p.1 - p.2 / 2 ∧ p.1 + p.2 / 2 ≤ 49 / 100) ∧
    (∀ p ∈ l, ∀ t ∈ T, p.2 / 2 ≤ |t - p.1|) ∧
    l.Pairwise (fun p q => p.1 + p.2 / 2 ≤ q.1 - q.2 / 2) ∧
    (98 / 100) ^ 2 / (16 * ((n : ℝ) + 1)) ≤ (l.map fun p => p.2 ^ 2 / 16).sum := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := exists_gaps T (-(49 / 100)) (49 / 100) (by norm_num)
  refine ⟨l, h1, h2, h3, ?_⟩
  have h := sq_sum_le (l.map Prod.snd)
  rw [h4, List.length_map, List.map_map] at h
  have e : (l.map fun p => p.2 ^ 2 / 16).sum = (l.map ((· ^ 2) ∘ Prod.snd)).sum / 16 := by
    clear h h1 h2 h3 h4 h5
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Function.comp]; ring
  have h0 : 0 ≤ (l.map ((· ^ 2) ∘ Prod.snd)).sum := by
    apply List.sum_nonneg; intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    simp only [Function.comp]; positivity
  have h6 : (l.length : ℝ) ≤ n + 1 := by exact_mod_cast h5.trans (by omega)
  have h7 := mul_le_mul_of_nonneg_right h6 h0
  rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
  norm_num at h ⊢
  linarith

/-- From the charges to the local constant. `d = |τ - τ'|`, `e` = waste in the window. -/
theorem local_constant_one (d e S : ℝ) (hd : 0 ≤ d)
    (hS : (98 / 100) ^ 2 / (16 * ((53 : ℕ) + 1 : ℝ)) ≤ S) (h : S * d ≤ e) : d ≤ 89963 / 100 * e := by
  have := mul_le_mul_of_nonneg_right hS hd
  norm_num at this; linarith

theorem local_constant_two (d e S : ℝ) (hd : 0 ≤ d)
    (hS : (98 / 100) ^ 2 / (16 * ((58 : ℕ) + 1 : ℝ)) ≤ S) (h : S * d ≤ e) : d ≤ 98293 / 100 * e := by
  have := mul_le_mul_of_nonneg_right hS hd
  norm_num at this; linarith

/-! ### 2. Counting corners -/

theorem sqrt_two_bounds : (1.41421356 : ℝ) < √2 ∧ √2 < 1.41421357 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `n` disjoint-per-square quarter discs of area `π/16` in the rectangle
`(ℓ + 1.98) × 1.98`, whose area with multiplicity is at most `|rectangle| + c`. -/
theorem corner_count_one (n : ℕ) (l w : ℝ) (hw : w ≤ 101 / 100) (hl : l ≤ √2 * w + √2)
    (h : n * (Real.pi / 16) ≤ (l + 198 / 100) * (198 / 100) + 1) : n ≤ 53 := by
  by_contra hn
  have h1 : (54 : ℝ) ≤ n := by exact_mod_cast (show 54 ≤ n by omega)
  have h2 := Real.pi_gt_d4
  have h3 := sqrt_two_bounds
  have h4 : √2 * w ≤ 1.41421357 * (101 / 100) := by nlinarith
  nlinarith

theorem corner_count_two (n : ℕ) (l w : ℝ) (hw : w ≤ 101 / 100) (hl : l ≤ √2 * w + √2)
    (h : n * (Real.pi / 16) ≤ (l + 198 / 100) * (198 / 100) + 2) : n ≤ 58 := by
  by_contra hn
  have h1 : (59 : ℝ) ≤ n := by exact_mod_cast (show 59 ≤ n by omega)
  have h2 := Real.pi_gt_d4
  have h3 := sqrt_two_bounds
  have h4 : √2 * w ≤ 1.41421357 * (101 / 100) := by nlinarith
  nlinarith

/-- A centre within `0.49` of a side: the triangle in the disc of radius `1/2` beyond that side
has area `a ≥ 0.01 √(0.0099)`, all of it waste, and this already pays for any tilt. -/
theorem cap_pays (d a : ℝ) (hd : d ≤ √2 / 2) (ha : 1 / 100 * √(99 / 10000) ≤ a) : d ≤ 711 * a := by
  have h1 : (9949 / 100000 : ℝ) < √(99 / 10000) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 := sqrt_two_bounds
  linarith [h3.2]

/-! ### 3. A point lies in at most four windows per direction -/

theorem window_count (k : ℕ) (w x : ℝ) (hw : 1 < w) :
    ((Finset.range k).filter fun j : ℕ => (j : ℝ) * w - 3 / 2 ≤ x ∧ x ≤ (j + 1) * w + 3 / 2).card
      ≤ 4 := by
  classical
  by_contra h
  push Not at h
  set A := (Finset.range k).filter fun j : ℕ => (j : ℝ) * w - 3 / 2 ≤ x ∧ x ≤ (j + 1) * w + 3 / 2
  have hne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hm := Finset.min'_mem A hne
  have hM := Finset.max'_mem A hne
  set m := A.min' hne
  set M := A.max' hne
  have hsub : A ⊆ Finset.Icc m M := fun j hj =>
    Finset.mem_Icc.2 ⟨Finset.min'_le A j hj, Finset.le_max' A j hj⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h4 : m + 4 ≤ M := by omega
  have h4' : (m : ℝ) + 4 ≤ M := by exact_mod_cast h4
  have a1 := (Finset.mem_filter.1 hm).2.2
  have a2 := (Finset.mem_filter.1 hM).2.1
  nlinarith

/-! ### 4. The sharp secant bound -/

/-- `1/cos - 1 ≤ (2√2 - 2) sin²` for angles up to `45°`. -/
theorem secant_sharp (C S : ℝ) (hS : 0 ≤ S) (hSC : S ≤ C) (h : C ^ 2 + S ^ 2 = 1) :
    1 / C - 1 ≤ (2 * √2 - 2) * S ^ 2 := by
  have r0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hb := sqrt_two_bounds
  have hC2 : 1 / 2 ≤ C ^ 2 := by nlinarith
  have hC : √2 / 2 ≤ C := by
    apply le_of_sq_le_sq _ (hS.trans hSC)
    rw [div_pow, r2]; linarith
  have hC0 : 0 < C := by linarith [hb.1]
  have hC1 : C ≤ 1 := by nlinarith
  rw [div_sub_one hC0.ne', div_le_iff₀ hC0]
  have e : S ^ 2 = (1 - C) * (1 + C) := by linarith
  rw [e]
  -- 1 ≤ (2√2 - 2) (1 + C) C, an increasing function of C, with equality at C = √2/2
  have key : 1 ≤ (2 * √2 - 2) * ((1 + C) * C) := by
    have m : (1 + √2 / 2) * (√2 / 2) ≤ (1 + C) * C := by nlinarith
    have : (2 * √2 - 2) * ((1 + √2 / 2) * (√2 / 2)) = 1 := by nlinarith
    calc (1 : ℝ) = _ := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by linarith [hb.1])
  nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ 1 - C by linarith)]

/-! ### 5. The contradiction -/

/-- `L = k w`; `D` = total waste; `E = Σ τ²`.  `grid`: the `k + 1` lines `x = j w`;
`energy`: rows and columns, overlap 16; `area`: `D = k² + c - L²`. The bound `K` only has to
satisfy `c + (2√2 - 2) ((1 + 3/10⁶) (16 C c)² + c) < K`. -/
theorem threshold (c C K k w D E : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hk : K ≤ k) (hK : 1 ≤ K)
    (hnum : c + (2 * 1.41421356238 - 2) * ((1 + 3 / 10 ^ 6) * (16 * C * c) ^ 2 + c) < K)
    (hw : 1 < w) (hw' : w ≤ 1 + 1 / 10 ^ 6)
    (area : D = k ^ 2 + c - (k * w) ^ 2) (hD : 0 ≤ D)
    (energy : E ≤ w ^ 2 * (16 * C * D) ^ 2 + D)
    (grid : (k + 1) * (k * w) ≤ k ^ 2 + c + (2 * √2 - 2) * E) : False := by
  have hb := sqrt_two_bounds
  have k0 : 0 < k := by linarith
  have w2' : 1 ≤ w ^ 2 := one_le_pow₀ hw.le
  have hDc : D ≤ c := by
    have : k ^ 2 * 1 ≤ k ^ 2 * w ^ 2 := mul_le_mul_of_nonneg_left w2' (sq_nonneg k)
    rw [mul_pow] at area; linarith
  have w2 : w ^ 2 ≤ 1 + 3 / 10 ^ 6 := by nlinarith
  have h1 : (16 * C * D) ^ 2 ≤ (16 * C * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hDc (by positivity)) 2
  have h2 : w ^ 2 * (16 * C * D) ^ 2 ≤ (1 + 3 / 10 ^ 6) * (16 * C * c) ^ 2 :=
    mul_le_mul w2 h1 (sq_nonneg _) (by norm_num)
  have hs : √2 < 1.41421356238 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set B : ℝ := (1 + 3 / 10 ^ 6) * (16 * C * c) ^ 2 + c with hB
  have hB0 : 0 ≤ B := by positivity
  have hE : E ≤ B := by linarith
  have h3 : (2 * √2 - 2) * E ≤ (2 * √2 - 2) * B :=
    mul_le_mul_of_nonneg_left hE (by linarith [hb.1])
  have h4 : (2 * √2 - 2) * B ≤ (2 * 1.41421356238 - 2) * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  have hg : (k + 1) * k ≤ (k + 1) * (k * w) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := mul_le_mul_of_nonneg_left hw.le k0.le
    linarith
  have e : (k + 1) * k = k ^ 2 + k := by ring
  linarith

/-- `c = 1`, `k ≥ 171782651`. -/
theorem threshold_one (k w D E : ℝ) (hk : 171782651 ≤ k) (hw : 1 < w) (hw' : w ≤ 1 + 1 / 10 ^ 6)
    (area : D = k ^ 2 + 1 - (k * w) ^ 2) (hD : 0 ≤ D)
    (energy : E ≤ w ^ 2 * (16 * (89963 / 100) * D) ^ 2 + D)
    (grid : (k + 1) * (k * w) ≤ k ^ 2 + 1 + (2 * √2 - 2) * E) : False :=
  threshold 1 (89963 / 100) 171782651 k w D E (by norm_num) (by norm_num) hk (by norm_num)
    (by norm_num) hw hw' area hD energy grid

/-- `c = 2`, `k ≥ 819712022`. -/
theorem threshold_two (k w D E : ℝ) (hk : 819712022 ≤ k) (hw : 1 < w) (hw' : w ≤ 1 + 1 / 10 ^ 6)
    (area : D = k ^ 2 + 2 - (k * w) ^ 2) (hD : 0 ≤ D)
    (energy : E ≤ w ^ 2 * (16 * (98293 / 100) * D) ^ 2 + D)
    (grid : (k + 1) * (k * w) ≤ k ^ 2 + 2 + (2 * √2 - 2) * E) : False :=
  threshold 2 (98293 / 100) 819712022 k w D E (by norm_num) (by norm_num) hk (by norm_num)
    (by norm_num) hw hw' area hD energy grid

end SquareCover.Improved
