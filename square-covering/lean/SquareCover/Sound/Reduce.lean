import SquareCover.Sound.Symm

/-! Lemma 7: the root boxes are enough. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem sq_turn (z : ℝ × ℝ) (c s : ℝ) : openSq 1 z (-s) c = openSq 1 z c s := by
  ext p
  have e1 : uc z (-s) c p = vc z c s p := by unfold uc vc; ring
  have e2 : vc z (-s) c p = -uc z c s p := by unfold uc vc; ring
  simp only [openSq, mem_ofPred_eq, e1, e2, abs_neg]
  exact and_comm

section
variable {μ : Measure (ℝ × ℝ)} {k : ℝ} (hμ : Sym μ k)
include hμ

theorem mass_swap (z : ℝ × ℝ) (c s : ℝ) : μ (openSq 1 z c s) = μ (openSq 1 (z.2, z.1) s c) := by
  conv_lhs => rw [← hμ.swap]
  rw [Measure.map_apply (show Measurable fun p : ℝ × ℝ => (p.2, p.1) from measurable_swap) (measurable_openSq _ _ _)]
  congr 1
  ext p
  have e1 : uc z c s (p.2, p.1) = uc (z.2, z.1) s c p := by unfold uc; ring
  have e2 : vc z c s (p.2, p.1) = -vc (z.2, z.1) s c p := by unfold vc; ring
  simp only [mem_preimage, openSq, mem_ofPred_eq, e1, e2, abs_neg]

theorem mass_flip (z : ℝ × ℝ) (c s : ℝ) : μ (openSq 1 z c s) = μ (openSq 1 (k - z.1, z.2) (-c) s) := by
  conv_lhs => rw [← hμ.flip]
  rw [Measure.map_apply (by fun_prop) (measurable_openSq _ _ _)]
  congr 1
  ext p
  have e1 : uc z c s (k - p.1, p.2) = uc (k - z.1, z.2) (-c) s p := by unfold uc; ring
  have e2 : vc z c s (k - p.1, p.2) = -vc (k - z.1, z.2) (-c) s p := by unfold vc; ring
  simp only [mem_preimage, openSq, mem_ofPred_eq, e1, e2, abs_neg]

theorem mass_rot (z : ℝ × ℝ) (c s : ℝ) : μ (openSq 1 z c s) = μ (openSq 1 (k - z.2, z.1) c s) := by
  rw [mass_swap hμ, mass_flip hμ, sq_turn]

theorem mass_neg (z : ℝ × ℝ) (c s : ℝ) : ∃ z', μ (openSq 1 z c s) = μ (openSq 1 z' c (-s)) := by
  refine ⟨(k - z.1, z.2), ?_⟩
  rw [mass_flip hμ, ← sq_turn, ← sq_turn, neg_neg]

/-- It is enough to look at directions in `[0, π/4]`. -/
theorem wlog_dir {B : ENNReal} (H : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ s → s ≤ c → μ (openSq 1 z c s) ≤ B)
    (z : ℝ × ℝ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) : μ (openSq 1 z c s) ≤ B := by
  have H1 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ s → 0 ≤ c → μ (openSq 1 z c s) ≤ B := by
    intro z c s h hs hc
    rcases le_total s c with hh | hh
    · exact H z c s h hs hh
    · rw [mass_swap hμ]; exact H _ s c (by linarith) hc hh
  have H2 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ c → μ (openSq 1 z c s) ≤ B := by
    intro z c s h hc
    rcases le_total 0 s with hh | hh
    · exact H1 z c s h hh hc
    · obtain ⟨z', e⟩ := mass_neg hμ z c s
      rw [e]; exact H1 z' c (-s) (by linarith [neg_sq s]) (by linarith) hc
  rcases le_total 0 c with hh | hh
  · exact H2 z c s h hh
  · rw [mass_flip hμ]; exact H2 _ (-c) s (by linarith [neg_sq c]) (by linarith)

end

/-- A square with centre far from the box has no mass. -/
theorem mass_far {μ : Measure (ℝ × ℝ)} {k : ℝ} (h0 : μ (SquareCover.box k)ᶜ = 0) {z : ℝ × ℝ} {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (hz : z.1 ≤ -1 ∨ k + 1 ≤ z.1 ∨ z.2 ≤ -1 ∨ k + 1 ≤ z.2) : μ (openSq 1 z c s) = 0 := by
  refine measure_mono_null (t := (SquareCover.box k)ᶜ) ?_ h0
  intro p hp hb
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
  obtain ⟨a, b⟩ := hp
  rw [abs_lt] at a b
  have q : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 < 1 := by nlinarith
  have q' : (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 < 1 := by
    have : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 = (c ^ 2 + s ^ 2) * ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) := by unfold uc vc; ring
    rw [this, h, one_mul] at q; exact q
  rcases hz with e | e | e | e <;> nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]

theorem good_all {μ : Measure (ℝ × ℝ)} {ε : ENNReal} {n : ℕ} (h0 : μ (SquareCover.box ((n : ℝ) / 4))ᶜ = 0) {X Y τ : ℝ}
    (hX : 0 ≤ X ∧ X ≤ 2 ^ 22) (hY : 0 ≤ Y ∧ Y ≤ 2 ^ 22) (h : Good μ ε n X Y τ) (g h' : ℤ) :
    μ (openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h' : ℝ) / 4 + Y / 2 ^ 24) (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ 1 + ε := by
  have x1 : 0 ≤ X / 2 ^ 24 := by have := hX.1; positivity
  have x2 : X / 2 ^ 24 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [hX.2]
  have y1 : 0 ≤ Y / 2 ^ 24 := by have := hY.1; positivity
  have y2 : Y / 2 ^ 24 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [hY.2]
  by_cases c1 : g < -4
  · rw [mass_far h0 (cos_sq_add_sin_sq _) (.inl ?_)]; · exact zero_le
    have : (g : ℝ) ≤ -5 := by exact_mod_cast (by omega : g ≤ -5)
    show (g : ℝ) / 4 + X / 2 ^ 24 ≤ -1; linarith
  by_cases c2 : n + 3 < g
  · rw [mass_far h0 (cos_sq_add_sin_sq _) (.inr (.inl ?_))]; · exact zero_le
    have : (n : ℝ) + 4 ≤ g := by exact_mod_cast (by omega : (n : ℤ) + 4 ≤ g)
    show (n : ℝ) / 4 + 1 ≤ (g : ℝ) / 4 + X / 2 ^ 24; linarith
  by_cases c3 : h' < -4
  · rw [mass_far h0 (cos_sq_add_sin_sq _) (.inr (.inr (.inl ?_)))]; · exact zero_le
    have : (h' : ℝ) ≤ -5 := by exact_mod_cast (by omega : h' ≤ -5)
    show (h' : ℝ) / 4 + Y / 2 ^ 24 ≤ -1; linarith
  by_cases c4 : n + 3 < h'
  · rw [mass_far h0 (cos_sq_add_sin_sq _) (.inr (.inr (.inr ?_)))]; · exact zero_le
    have : (n : ℝ) + 4 ≤ h' := by exact_mod_cast (by omega : (n : ℤ) + 4 ≤ h')
    show (n : ℝ) / 4 + 1 ≤ (h' : ℝ) / 4 + Y / 2 ^ 24; linarith
  exact h g h' (by omega) (by omega) (by omega) (by omega)

/-- **Lemma 7.** It is enough to know the root boxes. -/
theorem lemma7 (μ : Measure (ℝ × ℝ)) (n : ℕ) (ε : ENNReal) (hμ : Sym μ ((n : ℝ) / 4))
    (h0 : μ (SquareCover.box ((n : ℝ) / 4))ᶜ = 0)
    (hreg : ∀ X Y τ : ℝ, X ∈ Icc (0 : ℝ) (2 ^ 21) → Y ∈ Icc (0 : ℝ) (2 ^ 21) → τ ∈ Icc (2 ^ 16 : ℝ) 442368 → Good μ ε n X Y τ)
    (h11 : ∀ u v τ : ℝ, u ∈ Icc (0 : ℝ) 9437184 → v ∈ Icc (0 : ℝ) 9437184 → τ ∈ Icc (0 : ℝ) (2 ^ 16) →
      Good μ ε n (scaled true u τ) (scaled true v τ) τ)
    (h10 : ∀ u Y τ : ℝ, u ∈ Icc (0 : ℝ) 9437184 → Y ∈ Icc (0 : ℝ) (2 ^ 22) → τ ∈ Icc (0 : ℝ) (2 ^ 16) → Mid false Y τ →
      Good μ ε n (scaled true u τ) Y τ)
    (h00 : ∀ X Y τ : ℝ, X ∈ Icc (0 : ℝ) (2 ^ 21) → Y ∈ Icc (0 : ℝ) (2 ^ 21) → τ ∈ Icc (0 : ℝ) (2 ^ 16) → Mid false X τ →
      Mid false Y τ → Good μ ε n X Y τ) :
    ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1 + ε := by
  refine wlog_dir hμ fun z c s h1 hs hsc => ?_
  have hc : 0 < c := by nlinarith
  -- the tilt
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 2 ^ 20 * (s / (1 + c)) := ⟨_, rfl⟩
  have eτ : τ / 2 ^ 20 = s / (1 + c) := by rw [hτ]; field_simp
  have t0 : 0 ≤ τ := by rw [hτ]; positivity
  have t1 : τ ≤ 442368 := by
    have : s ≤ 0.7072 := by nlinarith
    rw [hτ, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have ec : cos (ang (τ / 2 ^ 20)) = c := by
    rw [cos_ang, eτ]
    have e : (1 + c) ^ 2 + s ^ 2 = 2 * (1 + c) := by linear_combination h1
    have e' : (1 + c) ^ 2 - s ^ 2 = 2 * (1 + c) * c := by linear_combination -h1
    rw [div_eq_iff (by positivity)]; field_simp; linear_combination e' - c * e
  have es : sin (ang (τ / 2 ^ 20)) = s := by
    rw [sin_ang, eτ]
    have e : (1 + c) ^ 2 + s ^ 2 = 2 * (1 + c) := by linear_combination h1
    rw [div_eq_iff (by positivity)]; field_simp; linear_combination -s * e
  -- the statement for one offset
  let P : ℝ → ℝ → Prop := fun X Y => ∀ g h' : ℤ, μ (openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h' : ℝ) / 4 + Y / 2 ^ 24) c s) ≤ 1 + ε
  have ofGood : ∀ X Y, 0 ≤ X ∧ X ≤ 2 ^ 22 → 0 ≤ Y ∧ Y ≤ 2 ^ 22 → Good μ ε n X Y τ → P X Y := by
    intro X Y hX hY hh g h'
    have := good_all h0 hX hY hh g h'
    rwa [ec, es] at this
  have rot : ∀ X Y, P (2 ^ 22 - Y) X → P X Y := by
    intro X Y hh g h'
    rw [mass_rot hμ]
    have := hh (n - h' - 1) g
    convert this using 4
    push_cast; ring
  have small : ∀ X Y, 0 ≤ X → X ≤ 2 ^ 21 → 0 ≤ Y → Y ≤ 2 ^ 21 → P X Y := by
    intro X Y x0 x1 y0 y1
    rcases le_total (2 ^ 16) τ with ht | ht
    · exact ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ (hreg X Y τ ⟨x0, x1⟩ ⟨y0, y1⟩ ⟨ht, t1⟩)
    · have s8 : s ≤ 1 / 8 := by
        have : s / (1 + c) ≤ 1 / 16 := by rw [← eτ, div_le_iff₀ (by positivity)]; linarith
        have c1 : c ≤ 1 := by nlinarith
        rw [div_le_iff₀ (by positivity)] at this; linarith
      have near : ∀ X, 0 ≤ X → X ≤ 9437184 * s → ∃ u ∈ Icc (0 : ℝ) 9437184, scaled true u τ = X := by
        intro X x0 hX
        rcases hs.eq_or_lt with h | h
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          rw [← h, mul_zero] at hX
          simp only [scaled, ite_true, zero_mul]; linarith
        · refine ⟨X / s, ⟨by positivity, by rw [div_le_iff₀ h]; exact hX⟩, ?_⟩
          simp only [scaled, ite_true, es]; field_simp
      have mid : ∀ X, 9437184 * s ≤ X → X ≤ 2 ^ 21 → Mid false X τ := by
        intro X a b
        refine .inr ⟨?_, ?_⟩ <;> rw [es] <;> linarith
      rcases le_total X (9437184 * s) with cx | cx <;> rcases le_total Y (9437184 * s) with cy | cy
      · obtain ⟨u, hu, eu⟩ := near X x0 cx
        obtain ⟨v, hv, ev⟩ := near Y y0 cy
        refine ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ ?_
        rw [← eu, ← ev]; exact h11 u v τ hu hv ⟨t0, ht⟩
      · obtain ⟨u, hu, eu⟩ := near X x0 cx
        refine ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ ?_
        rw [← eu]; exact h10 u Y τ hu ⟨y0, by linarith⟩ ⟨t0, ht⟩ (mid Y cy y1)
      · obtain ⟨u, hu, eu⟩ := near Y y0 cy
        refine rot _ _ (rot _ _ (rot _ _ ?_))
        rw [show (2 : ℝ) ^ 22 - (2 ^ 22 - Y) = Y by ring]
        refine ofGood Y (2 ^ 22 - X) ⟨y0, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
        rw [← eu]
        refine h10 u _ τ hu ⟨by linarith, by linarith⟩ ⟨t0, ht⟩ (.inr ⟨?_, ?_⟩) <;> rw [es] <;> linarith
      · exact ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ (h00 X Y τ ⟨x0, x1⟩ ⟨y0, y1⟩ ⟨t0, ht⟩ (mid X cx x1) (mid Y cy y1))
  have full : ∀ X Y, 0 ≤ X → X ≤ 2 ^ 22 → 0 ≤ Y → Y ≤ 2 ^ 22 → P X Y := by
    intro X Y x0 x1 y0 y1
    rcases le_total X (2 ^ 21) with cx | cx <;> rcases le_total Y (2 ^ 21) with cy | cy
    · exact small X Y x0 cx y0 cy
    · exact rot _ _ (small _ _ (by linarith) (by linarith) x0 cx)
    · refine rot _ _ (rot _ _ (rot _ _ ?_))
      rw [show (2 : ℝ) ^ 22 - (2 ^ 22 - Y) = Y by ring]
      exact small _ _ y0 cy (by linarith) (by linarith)
    · exact rot _ _ (rot _ _ (small _ _ (by linarith) (by linarith) (by linarith) (by linarith)))
  have f1 := Int.floor_le (4 * z.1)
  have f2 := Int.lt_floor_add_one (4 * z.1)
  have f3 := Int.floor_le (4 * z.2)
  have f4 := Int.lt_floor_add_one (4 * z.2)
  have := full ((z.1 - ⌊4 * z.1⌋ / 4) * 2 ^ 24) ((z.2 - ⌊4 * z.2⌋ / 4) * 2 ^ 24) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) ⌊4 * z.1⌋ ⌊4 * z.2⌋
  convert this using 3
  ext
  · simp only; field_simp; ring
  · simp only; field_simp; ring

end SquareCover.Sound
