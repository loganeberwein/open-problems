/- The exact `μ₅`-mass of the open unit square with centre `(2.46723, 0.52845)` whose tilt has
   half-angle tangent `30009/10⁶` (the tilt `θ = 0.06` to four places). -/
import SquareCover.Large.Sound
import SquareCover.Final

namespace SquareCover.Large

open MeasureTheory Set SquareCover SquareCover.Geo SquareCover.Final

/-- cosine and sine of the tilt -/
noncomputable def c0 : ℝ := cof (30009/1000000)
noncomputable def s0 : ℝ := sof (30009/1000000)

/-- the square -/
noncomputable def Q0 : Set (ℝ × ℝ) := openSq 1 (246723/100000, 52845/100000) (cof (30009/1000000)) (sof (30009/1000000))

theorem c0_val : cof (30009/1000000) = 999099459919/1000900540081 := by
  unfold cof; norm_num
theorem s0_val : sof (30009/1000000) = 60018000000/1000900540081 := by
  unfold sof; norm_num

theorem tilt0 : Small.Tilt (cof (30009/1000000)) (sof (30009/1000000)) := by
  refine ⟨unit_of _, ?_, ?_, ?_⟩
  · rw [s0_val]; norm_num
  · rw [s0_val]; norm_num
  · rw [c0_val]; norm_num

theorem RS_Q0 : (∫ p in Q0, fw 1 p)
    = Small.Ab (cof (30009/1000000)) (sof (30009/1000000))
          (52845/100000 - (sof (30009/1000000) + cof (30009/1000000))/2)
      + Small.Eb (cof (30009/1000000)) (sof (30009/1000000))
          (52845/100000 - (sof (30009/1000000) + cof (30009/1000000))/2) := by
  have T := tilt0
  have hs := T.s_pos
  have hc : 0 < cof (30009/1000000) := lt_of_lt_of_le (by norm_num) T.c_ge
  unfold Q0
  rw [openSq_eq_rect, fw_below hc hs T.unit (by norm_num) (by norm_num), one_mul]
  unfold Ew Small.Ab Small.Eb
  rw [below0 T, below0 T, below0 T, below0 T, zero_sub]
  ring

theorem near0 {p : ℝ × ℝ} (hp : p ∈ Q0) :
    193/100 < p.1 ∧ p.1 < 2997/1000 ∧ p.2 < 106/100 ∧ -1/100 < p.2 := by
  have h1 := abs_lt.1 hp.1
  have h2 := abs_lt.1 hp.2
  have T := tilt0
  have hu := T.unit
  have e1 : p.1 - 246723/100000 = cof (30009/1000000) * uc (246723/100000, 52845/100000)
        (cof (30009/1000000)) (sof (30009/1000000)) p
      - sof (30009/1000000) * vc (246723/100000, 52845/100000)
        (cof (30009/1000000)) (sof (30009/1000000)) p := by
    simp only [uc, vc]; linear_combination (-(p.1 - 246723/100000)) * hu
  have e2 : p.2 - 52845/100000 = sof (30009/1000000) * uc (246723/100000, 52845/100000)
        (cof (30009/1000000)) (sof (30009/1000000)) p
      + cof (30009/1000000) * vc (246723/100000, 52845/100000)
        (cof (30009/1000000)) (sof (30009/1000000)) p := by
    simp only [uc, vc]; linear_combination (-(p.2 - 52845/100000)) * hu
  have m : ∀ k w : ℝ, 0 ≤ k → -(1/2) < w → w < 1/2 → -(k/2) ≤ k * w ∧ k * w ≤ k/2 :=
    fun k w hk a b => ⟨by nlinarith, by nlinarith⟩
  have hc : (0:ℝ) ≤ cof (30009/1000000) := le_trans (by norm_num) T.c_ge
  have c1 := m _ _ hc h1.1 h1.2
  have s1 := m _ _ T.s_pos.le h1.1 h1.2
  have c2 := m _ _ hc h2.1 h2.2
  have s2 := m _ _ T.s_pos.le h2.1 h2.2
  have v : (cof (30009/1000000) + sof (30009/1000000))/2 < 52914/100000 := by
    rw [c0_val, s0_val]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem area0 : Gen.area 5 Q0 = 1 - ∫ p in Q0, fw 1 p := by
  have T := tilt0
  have mQ : MeasurableSet Q0 := Gen.openSq_measurable _ _ _
  have vQ : volume Q0 = 1 := Gen.openSq_volume _ _ _ T.unit
  have ifw : IntegrableOn (fw 1) Q0 := by
    unfold Q0; rw [openSq_eq_rect]; exact fw_int T.unit _ _ _ _
  have i1 : IntegrableOn (fun _ : ℝ × ℝ => (1:ℝ)) Q0 :=
    integrableOn_const (by rw [vQ]; exact ENNReal.one_ne_top)
  have e : (∫ p in Q0, (1 - fw 1 p)) = 1 - ∫ p in Q0, fw 1 p := by
    rw [integral_sub i1 ifw, setIntegral_const, measureReal_def, vQ]
    simp
  rw [← e]
  unfold Gen.area
  have mbox : MeasurableSet (box ((5:ℕ):ℝ)) := measurableSet_Icc.prod measurableSet_Icc
  rw [← setIntegral_indicator mbox]
  refine setIntegral_congr_fun mQ fun p hp => ?_
  obtain ⟨a, b, c, d⟩ := near0 hp
  have W := Gen.w_bounds
  by_cases h : 0 ≤ p.2
  · have hb : p ∈ box ((5:ℕ):ℝ) := by
      refine ⟨⟨?_, ?_⟩, h, ?_⟩ <;> push_cast <;> linarith
    rw [indicator_of_mem hb]
    unfold Gen.rho fw
    rw [indicator_of_notMem (show p.2 ∉ Iio (0:ℝ) from not_lt.2 h), (W p.1).2.2.2 (by linarith),
      (W ((5:ℕ) - p.1)).2.2.2 (by push_cast; linarith),
      (W ((5:ℕ) - p.2)).2.2.2 (by push_cast; linarith)]
    ring
  · have hb : p ∉ box ((5:ℕ):ℝ) := fun hh => h hh.2.1
    rw [indicator_of_notMem hb]
    unfold fw
    rw [indicator_of_mem (show p.2 ∈ Iio (0:ℝ) from not_le.1 h),
      (W p.2).2.2.1 (by linarith [not_le.1 h])]
    ring

theorem S0 (d : ℝ → ℝ) (e : ℝ → ℝ × ℝ) (h : ∀ t ∈ Ioo (0:ℝ) 1, e t ∉ Q0) : Gen.S d e Q0 = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t ht => indicator_of_notMem (show t ∉ e ⁻¹' Q0 from h t ht) _

theorem top0 : Gen.side 5 (Gen.top 5) Q0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => S0 _ _ fun t ht h => ?_
  have := (near0 h).2.2.1
  simp only [Gen.top, Nat.cast_ofNat] at this
  linarith [ht.2]

theorem lft0 : Gen.side 5 Gen.lft Q0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => S0 _ _ fun t ht h => ?_
  have := (near0 h).1
  simp only [Gen.lft] at this
  linarith [ht.2]

theorem rgt0 : Gen.side 5 (Gen.rgt 5) Q0 = 0 := by
  refine Finset.sum_eq_zero fun j _ => S0 _ _ fun t ht h => ?_
  have := (near0 h).2.1
  simp only [Gen.rgt, Nat.cast_ofNat] at this
  linarith [ht.2]

theorem bot0 : Gen.side 5 Gen.bot Q0 = 315/1000 := by
  unfold Gen.side
  rw [Finset.sum_eq_single 2]
  · have T := tilt0
    have hs := T.s_pos
    have hc : 0 < cof (30009/1000000) := lt_of_lt_of_le (by norm_num) T.c_ge
    have e : Gen.dens 5 2 = dof false := by
      unfold Gen.dens; rw [if_neg (by decide), lam_dof]
    have eb : Gen.bot 2 = fun t => (((2:ℕ) : ℝ), t) := rfl
    rw [e, eb]
    unfold Q0
    rw [vert T.unit hc hs]
    simp only [cond_false, Small.CM, Small.lo, Small.hi, Small.m, c0_val, s0_val, Nat.cast_ofNat]
    norm_num [Small.Lam, Small.cl]
  · intro j _ hj
    refine S0 _ _ fun t _ h => ?_
    have h1 := (near0 h).1
    have h2 := (near0 h).2.1
    simp only [Gen.bot] at h1 h2
    have : j = 2 := by
      have a : 1 < j := by exact_mod_cast (show (1:ℝ) < j by linarith)
      have b : j < 3 := by exact_mod_cast (show (j:ℝ) < 3 by linarith)
      omega
    exact hj this
  · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h

/-- **The exact mass**, a rational number. -/
theorem F_Q0 : Gen.F 5 Q0 = 1 - (∫ p in Q0, fw 1 p) + 315/1000 := by
  unfold Gen.F
  rw [area0, bot0, top0, lft0, rgt0]
  ring

theorem F_Q0_eq : ∃ r : ℚ, Gen.F 5 Q0 = r ∧ 9994/10000 < r ∧ r < 9995/10000 := by
  have c := c0_val
  have s := s0_val
  set b : ℚ := 52845/100000 - (60018000000/1000900540081 + 999099459919/1000900540081)/2 with hb
  set C : ℚ := 999099459919/1000900540081 with hC
  set S : ℚ := 60018000000/1000900540081 with hS
  refine ⟨1 - ((-b)^2 / (2 * S * C)
      + (26/100 * (1 - (C + S - (1 - b))^2 / (2 * S * C)) + 24/100 * (((3/4 - b) - S/2) / C)
        - 1/2 * (((1/4 - b) - S/2) / C))) + 315/1000, ?_, ?_, ?_⟩
  · rw [F_Q0, RS_Q0]
    have eb : (52845/100000 : ℝ) - (sof (30009/1000000) + cof (30009/1000000))/2 = (b : ℝ) := by
      rw [c, s, hb]; push_cast; ring
    have ec : cof (30009/1000000) = (C : ℝ) := by rw [c, hC]; push_cast; ring
    have es : sof (30009/1000000) = (S : ℝ) := by rw [s, hS]; push_cast; ring
    rw [eb, ec, es]
    have N1 : Small.N (C:ℝ) S (-b) = ((-b : ℝ))^2 / (2 * S * C) := by
      unfold Small.N
      rw [if_neg (by rw [hb]; norm_num), if_pos (by rw [hb, hS]; norm_num)]
    have N2 : Small.N (C:ℝ) S (1 - b) = 1 - ((C:ℝ) + S - (1 - b))^2 / (2 * S * C) := by
      unfold Small.N
      rw [if_neg (by rw [hb]; norm_num), if_neg (by rw [hb, hS]; norm_num),
        if_neg (by rw [hb, hC]; norm_num), if_pos (by rw [hb, hC, hS]; norm_num)]
    have N3 : Small.N (C:ℝ) S (3/4 - b) = ((3/4 - (b:ℝ)) - S/2) / C := by
      unfold Small.N
      rw [if_neg (by rw [hb]; norm_num), if_neg (by rw [hb, hS]; norm_num),
        if_pos (by rw [hb, hC]; norm_num)]
    have N4 : Small.N (C:ℝ) S (1/4 - b) = ((1/4 - (b:ℝ)) - S/2) / C := by
      unfold Small.N
      rw [if_neg (by rw [hb]; norm_num), if_neg (by rw [hb, hS]; norm_num),
        if_pos (by rw [hb, hC]; norm_num)]
    unfold Small.Ab Small.Eb
    rw [N1, N2, N3, N4]
    push_cast
    ring
  · rw [hb, hC, hS]; norm_num
  · rw [hb, hC, hS]; norm_num

/-- The same for the measure `μ₅`. -/
theorem mu_Q0 : ∃ r : ℚ, Gen.mu 5 Q0 = ENNReal.ofReal r ∧ 9994/10000 < r ∧ r < 9995/10000 := by
  obtain ⟨r, h, h1, h2⟩ := F_Q0_eq
  refine ⟨r, ?_, h1, h2⟩
  rw [Gen.mu_apply 5 (by norm_num) Q0 (Gen.openSq_measurable _ _ _)
    (by rw [Q0, Gen.openSq_volume _ _ _ tilt0.unit]; exact ENNReal.one_ne_top), h]

end SquareCover.Large
