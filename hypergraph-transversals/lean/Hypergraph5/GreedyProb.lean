import Hypergraph5.GreedyTree

/-!
# The probability computation

The labels are independent and uniform on `[0,1]`. The probability of the depth `k` event at a
vertex, given its label `t`, is compared with `r k t`.
-/

namespace Hypergraph.Greedy

open Finset MeasureTheory

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def ν : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure ν := ⟨by simp [ν, Measure.restrict_apply_univ]⟩

noncomputable def μ (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => ν

instance : IsProbabilityMeasure (μ ι) := by unfold μ; infer_instance

def Dep (A : Set (ι → ℝ)) (S : Set ι) : Prop :=
  ∀ ω ω' : ι → ℝ, (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

theorem indep_two {A B : Set (ι → ℝ)} {S : Set ι} (hA : Dep A S) (hB : Dep B Sᶜ)
    (mA : MeasurableSet A) (mB : MeasurableSet B) : μ ι (A ∩ B) = μ ι A * μ ι B := by
  classical
  set p : ι → Prop := fun i => i ∈ S with hp
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p with he
  have hmp : MeasurePreserving e (μ ι)
      ((Measure.pi fun _ : Subtype p => ν).prod (Measure.pi fun _ : {i // ¬p i} => ν)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) p
  set A' : Set (Subtype p → ℝ) := {x | e.symm (x, fun _ => 0) ∈ A} with hA'
  set B' : Set ({i // ¬p i} → ℝ) := {y | e.symm (fun _ => 0, y) ∈ B} with hB'
  have mA' : MeasurableSet A' := (e.symm.measurable.comp (measurable_prodMk_right)) mA
  have mB' : MeasurableSet B' := (e.symm.measurable.comp (measurable_prodMk_left)) mB
  have e1 : A = e ⁻¹' (A' ×ˢ Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, hA', Set.mem_setOf_eq]
    refine hA _ _ fun i hi => ?_
    change ω i = (Equiv.piEquivPiSubtypeProd p (fun _ => ℝ)).symm ((e ω).1, fun _ => 0) i
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p i from hi)]
    rfl
  have e2 : B = e ⁻¹' (Set.univ ×ˢ B') := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, hB', Set.mem_setOf_eq]
    refine hB _ _ fun i hi => ?_
    have hi' : i ∉ S := hi
    change ω i = (Equiv.piEquivPiSubtypeProd p (fun _ => ℝ)).symm (fun _ => 0, (e ω).2) i
    rw [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬p i from hi')]
    rfl
  have e3 : A ∩ B = e ⁻¹' (A' ×ˢ B') := by
    conv_lhs => rw [e1, e2]
    rw [← Set.preimage_inter, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  have hAm : μ ι A = (Measure.pi fun _ : Subtype p => ν) A' := by
    conv_lhs => rw [e1]
    rw [hmp.measure_preimage (mA'.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod,
      measure_univ, mul_one]
  have hBm : μ ι B = (Measure.pi fun _ : {i // ¬p i} => ν) B' := by
    conv_lhs => rw [e2]
    rw [hmp.measure_preimage (MeasurableSet.univ.prod mB').nullMeasurableSet, Measure.prod_prod,
      measure_univ, one_mul]
  rw [hAm, hBm, e3, hmp.measure_preimage (mA'.prod mB').nullMeasurableSet, Measure.prod_prod]

theorem indep_family {κ : Type} [DecidableEq κ] (A : κ → Set (ι → ℝ)) (S : κ → Set ι)
    (s : Finset κ) (hA : ∀ j ∈ s, Dep (A j) (S j)) (mA : ∀ j ∈ s, MeasurableSet (A j))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    μ ι (⋂ j ∈ s, A j) = ∏ j ∈ s, μ ι (A j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      indep_two (S := S a) (hA a (mem_insert_self _ _)) ?_ (mA a (mem_insert_self _ _))
        (s.measurableSet_biInter fun j hj => mA j (mem_insert_of_mem hj)),
      ih (fun j hj => hA j (mem_insert_of_mem hj)) (fun j hj => mA j (mem_insert_of_mem hj))
        (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))]
    intro ω ω' h
    simp only [Set.mem_iInter]
    refine forall₂_congr fun j hj => ?_
    refine hA j (mem_insert_of_mem hj) ω ω' fun i hi => h i fun hia => ?_
    have hja : j ≠ a := fun e => ha (e ▸ hj)
    exact Set.disjoint_left.1 (hd j (mem_insert_of_mem hj) a (mem_insert_self _ _) hja) hi hia

theorem measurable_update_pair (i : ι) :
    Measurable fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1 := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j = i
  · subst h; simpa using measurable_fst
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_snd

/-- resampling one coordinate does not change the law -/
theorem resample (i : ι) :
    MeasurePreserving (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) (ν.prod (μ ι)) (μ ι) := by
  refine ⟨measurable_update_pair i, ?_⟩
  unfold μ
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_update_pair i) (MeasurableSet.univ_pi hs)]
  have : (fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (Function.update s i Set.univ) := by
    ext ⟨x, ω⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [hj] using h2 j
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase univ (fun j => ν (s j)) (mem_univ i),
    ← Finset.mul_prod_erase univ (fun j => ν (Function.update s i Set.univ j)) (mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- the probability of `A` given that coordinate `i` equals `t` -/
noncomputable def cond (A : Set (ι → ℝ)) (i : ι) (t : ℝ) : ℝ :=
  (μ ι).real {ω | Function.update ω i t ∈ A}

theorem measurable_cond {A : Set (ι → ℝ)} (mA : MeasurableSet A) (i : ι) :
    Measurable (cond A i) := by
  have : MeasurableSet ((fun q : ℝ × (ι → ℝ) => Function.update q.2 i q.1) ⁻¹' A) :=
    measurable_update_pair i mA
  exact (measurable_measure_prodMk_left this).ennreal_toReal

theorem cond_mem (A : Set (ι → ℝ)) (i : ι) (t : ℝ) : 0 ≤ cond A i t ∧ cond A i t ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem intervalIntegrable_cond {A : Set (ι → ℝ)} (mA : MeasurableSet A) (i : ι) (a b : ℝ) :
    IntervalIntegrable (cond A i) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    (measurable_cond mA i).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  show ‖cond A i t‖ ≤ 1
  rw [Real.norm_of_nonneg (cond_mem A i t).1]
  exact (cond_mem A i t).2

theorem measureReal_eq_integral_cond {A : Set (ι → ℝ)} (mA : MeasurableSet A) (i : ι) :
    (μ ι).real A = ∫ x, cond A i x ∂ν := by
  have h := (resample i).measure_preimage mA.nullMeasurableSet
  rw [Measure.prod_apply (measurable_update_pair i mA)] at h
  unfold cond Measure.real
  refine Eq.trans ?_ (integral_toReal
    (measurable_measure_prodMk_left (measurable_update_pair i mA)).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm
  exact congrArg ENNReal.toReal h.symm

/-- restricting to labels below `t` integrates the conditional probability up to `t` -/
theorem measureReal_le_inter {A : Set (ι → ℝ)} (mA : MeasurableSet A) (i : ι) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (μ ι).real ({ω | ω i ≤ t} ∩ A) = ∫ x in (0:ℝ)..t, cond A i x := by
  have mL : MeasurableSet {ω : ι → ℝ | ω i ≤ t} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  rw [measureReal_eq_integral_cond (mL.inter mA) i]
  have : (fun x => cond ({ω | ω i ≤ t} ∩ A) i x) = (Set.Iic t).indicator (cond A i) := by
    funext x
    unfold cond
    by_cases h : x ≤ t
    · rw [Set.indicator_of_mem (show x ∈ Set.Iic t from h)]
      congr 1; ext ω; simp [h]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Iic t from h)]
      have : {ω : ι → ℝ | Function.update ω i x ∈ {ω | ω i ≤ t} ∩ A} = ∅ := by
        ext ω; simp [h]
      rw [this, measureReal_empty]
  rw [this, integral_indicator measurableSet_Iic, ν, Measure.restrict_restrict measurableSet_Iic,
    intervalIntegral.integral_of_le ht.1]
  have e : Set.Iic t ∩ Set.Icc 0 1 = Set.Icc 0 t := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  rw [e, integral_Icc_eq_integral_Ioc]

theorem measure_eq_coord {i j : ι} (hij : i ≠ j) : μ ι {ω | ω i = ω j} = 0 := by
  have mA : MeasurableSet {ω : ι → ℝ | ω i = ω j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have h0 : ∀ x, cond {ω : ι → ℝ | ω i = ω j} i x = 0 := by
    intro x
    unfold cond
    have : {ω : ι → ℝ | Function.update ω i x ∈ {ω | ω i = ω j}} = (Function.eval j : (ι → ℝ) → ℝ) ⁻¹' ({x} : Set ℝ) := by
      ext ω
      simp [Function.update_of_ne hij.symm, eq_comm]
    have h1 : μ ι ((Function.eval j : (ι → ℝ) → ℝ) ⁻¹' ({x} : Set ℝ)) = ν {x} :=
      (measurePreserving_eval (fun _ : ι => ν) j).measure_preimage
        (measurableSet_singleton x).nullMeasurableSet
    have h2 : ν {x} = 0 := by
      rw [ν, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [this, measureReal_def, h1, h2, ENNReal.toReal_zero]
  have : (μ ι).real {ω : ι → ℝ | ω i = ω j} = 0 := by
    rw [measureReal_eq_integral_cond mA i]
    simp [h0]
  exact (measureReal_eq_zero_iff).1 this

end Product

/-! ## Monotonicity of the recursion -/

theorem r_step {a b : ℕ} (h : ∀ u ∈ Set.Icc (0:ℝ) 1, r a u ≤ r b u) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, r (b + 1) u ≤ r (a + 1) u := by
  intro t ht
  show 1 - _ ≤ 1 - _
  refine sub_le_sub_left ?_ 1
  refine intervalIntegral.integral_mono_on ht.1
    (((r_continuous a).pow 12).intervalIntegrable _ _)
    (((r_continuous b).pow 12).intervalIntegrable _ _) fun u hu => ?_
  have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
  exact pow_le_pow_left₀ (r_mem a u hu').1 (h u hu') 12

/-- the even iterates lie above `r 4`, the odd ones below -/
theorem r_four {k : ℕ} (hk : k ≤ 4) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (Even k → r 4 t ≤ r k t) ∧ (Odd k → r k t ≤ r 4 t) := by
  have h10 : ∀ u ∈ Set.Icc (0:ℝ) 1, r 1 u ≤ r 0 u := fun u hu => (r_mem 1 u hu).2
  have h20 : ∀ u ∈ Set.Icc (0:ℝ) 1, r 2 u ≤ r 0 u := fun u hu => (r_mem 2 u hu).2
  have h13 := r_step h20
  have h42 := r_step h13
  have h12 := r_step h10
  have h32 := r_step h12
  have h34 := r_step h32
  have h40 : r 4 t ≤ r 0 t := (r_mem 4 t ht).2
  interval_cases k
  · exact ⟨fun _ => h40, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => (h13 t ht).trans (h34 t ht)⟩
  · exact ⟨fun _ => h42 t ht, fun h => absurd h (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => h34 t ht⟩
  · exact ⟨fun _ => le_rfl, fun h => absurd h (by decide)⟩

/-! ## The greedy events -/

variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {inc : I → Finset W} {R : Finset W}

def E (inc : I → Finset W) (R : Finset W) (k : ℕ) (w : W) (g : Option I) : Set (W × Fin 2 → ℝ) :=
  {ω | Ev inc R ω k w g}

theorem measurable_ok (w : W) : MeasurableSet {ω : W × Fin 2 → ℝ | ok R ω w} := by
  unfold ok
  show MeasurableSet ({_ω : W × Fin 2 → ℝ | w ∈ R} ∪ {ω | ω (w, 1) < r 4 (ω (w, 0)) ^ 12})
  refine (MeasurableSet.const _).union ?_
  exact measurableSet_lt (measurable_pi_apply _)
    ((((r_continuous 4).measurable).comp (measurable_pi_apply _)).pow_const 12)

/-- the event that the child `p` blocks a vertex with label `t` -/
def C (inc : I → Finset W) (R : Finset W) (k : ℕ) (t : ℝ) (p : I × W) : Set (W × Fin 2 → ℝ) :=
  {ω | ω (p.2, 0) ≤ t} ∩ E inc R k p.2 (some p.1)

theorem E_succ (k : ℕ) (w : W) (g : Option I) :
    E inc R (k + 1) w g = {ω | ok R ω w} ∩
      ⋂ p ∈ children inc w g, ({ω | ω (p.2, 0) ≤ ω (w, 0)} ∩ E inc R k p.2 (some p.1))ᶜ := by
  ext ω
  simp only [E, Ev, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, not_and]

theorem measurable_E : ∀ (k : ℕ) (w : W) (g : Option I), MeasurableSet (E inc R k w g)
  | 0, w, _ => by
    simpa only [E, Ev] using measurable_ok (R := R) w
  | k + 1, w, g => by
    rw [E_succ]
    refine (measurable_ok w).inter ((children inc w g).measurableSet_biInter fun p _ => ?_)
    exact ((measurableSet_le (measurable_pi_apply (p.2, (0 : Fin 2)))
      (measurable_pi_apply (w, (0 : Fin 2)))).inter
      (measurable_E k p.2 (some p.1))).compl

def coords (s : Finset W) : Set (W × Fin 2) := {q | q.1 ∈ s}

theorem ok_dep (ω ω' : W × Fin 2 → ℝ) (w : W) (h : ∀ j, ω (w, j) = ω' (w, j)) :
    ok R ω w ↔ ok R ω' w := by
  unfold ok; rw [h 0, h 1]

theorem mem_supp_self (k : ℕ) (w : W) (g : Option I) : w ∈ supp inc k w g := by
  cases k <;> simp [supp]

theorem E_dep : ∀ (k : ℕ) (w : W) (g : Option I), Dep (E inc R k w g) (coords (supp inc k w g))
  | 0, w, g => fun ω ω' h => by
    simp only [E, Ev, Set.mem_setOf_eq]
    exact ok_dep ω ω' w fun j => h (w, j) (by simp [coords, supp])
  | k + 1, w, g => fun ω ω' h => by
    have hw : ∀ j, ω (w, j) = ω' (w, j) := fun j =>
      h (w, j) (mem_supp_self (inc := inc) (k + 1) w g)
    simp only [E, Ev, Set.mem_setOf_eq]
    refine and_congr (ok_dep ω ω' w hw) (forall₂_congr fun p hp => ?_)
    have hsub : supp inc k p.2 (some p.1) ⊆ supp inc (k + 1) w g := by
      intro z hz
      rw [supp]
      exact mem_insert_of_mem (mem_biUnion.2 ⟨p, hp, hz⟩)
    have h2 : ω (p.2, 0) = ω' (p.2, 0) := h _ (hsub (mem_supp_self (inc := inc) _ _ _))
    have h3 := E_dep k p.2 (some p.1) ω ω' fun q hq => h q (hsub hq)
    simp only [E, Set.mem_setOf_eq] at h3
    rw [h2, hw 0, h3]

/-- the conditional probability of the depth `k` event at `w` given its label -/
noncomputable def P (inc : I → Finset W) (R : Finset W) (k : ℕ) (w : W) (g : Option I) (t : ℝ) : ℝ :=
  cond (E inc R k w g) (w, 0) t

noncomputable def okP (R : Finset W) (w : W) (t : ℝ) : ℝ := if w ∈ R then 1 else r 4 t ^ 12

theorem ok_prob (w : W) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (μ (W × Fin 2)).real {ω | ok R (Function.update ω (w, 0) t) w} = okP R w t := by
  unfold okP
  have h10 : ((w, 1) : W × Fin 2) ≠ (w, 0) := by simp
  split_ifs with hw
  · have : {ω : W × Fin 2 → ℝ | ok R (Function.update ω (w, 0) t) w} = Set.univ := by
      ext ω; simp [ok, hw]
    rw [this, probReal_univ]
  · have hr := r_mem 4 t ht
    have h12 : 0 ≤ r 4 t ^ 12 ∧ r 4 t ^ 12 ≤ 1 := ⟨pow_nonneg hr.1 _, pow_le_one₀ hr.1 hr.2⟩
    have : {ω : W × Fin 2 → ℝ | ok R (Function.update ω (w, 0) t) w} =
        Function.eval (w, 1) ⁻¹' Set.Iio (r 4 t ^ 12) := by
      ext ω
      simp [ok, hw, Function.update_of_ne h10]
    have h1 : μ (W × Fin 2) (Function.eval (w, 1) ⁻¹' Set.Iio (r 4 t ^ 12)) =
        ν (Set.Iio (r 4 t ^ 12)) :=
      (measurePreserving_eval (fun _ : W × Fin 2 => ν) (w, 1)).measure_preimage
        measurableSet_Iio.nullMeasurableSet
    have h2 : ν (Set.Iio (r 4 t ^ 12)) = ENNReal.ofReal (r 4 t ^ 12) := by
      rw [ν, Measure.restrict_apply measurableSet_Iio]
      have : Set.Iio (r 4 t ^ 12) ∩ Set.Icc 0 1 = Set.Ico 0 (r 4 t ^ 12) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (h.2.le).trans h12.2⟩⟩
      rw [this, Real.volume_Ico, sub_zero]
    rw [this, measureReal_def, h1, h2, ENNReal.toReal_ofReal h12.1]

theorem P_zero (w : W) (g : Option I) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P inc R 0 w g t = okP R w t := by
  unfold P cond
  rw [← ok_prob w ht]
  rfl

/-- the branches are independent -/
theorem P_succ (hg : NoCycle inc) [Nonempty I] {k : ℕ} (hk : k ≤ 4) (w : W) (g : Option I)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    P inc R (k + 1) w g t = okP R w t *
      ∏ p ∈ children inc w g, (1 - ∫ u in (0:ℝ)..t, P inc R k p.2 (some p.1) u) := by
  set i : W × Fin 2 := (w, 0) with hi
  have hupd : ∀ (ω : W × Fin 2 → ℝ) (q : W × Fin 2), q.1 ≠ w → Function.update ω i t q = ω q :=
    fun ω q hq => Function.update_of_ne (fun h => hq (by rw [h])) _ _
  set okset : Set (W × Fin 2 → ℝ) := {ω | ok R (Function.update ω i t) w} with hokset
  have hset : {ω | Function.update ω i t ∈ E inc R (k + 1) w g} =
      okset ∩ ⋂ p ∈ children inc w g, (C inc R k t p)ᶜ := by
    ext ω
    simp only [hokset, E, Ev, C, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, not_and]
    refine and_congr_right fun _ => forall₂_congr fun p hp => ?_
    have hne : p.2 ≠ w := (mem_children.1 hp).2.2.2
    have hw : w ∉ supp inc k p.2 (some p.1) := not_mem_supp hg hk hp
    have h3 := E_dep (inc := inc) (R := R) k p.2 (some p.1) (Function.update ω i t) ω
      fun q hq => hupd ω q fun h => hw (h ▸ hq)
    simp only [E, Set.mem_setOf_eq] at h3
    rw [hupd ω (p.2, 0) hne, h3, show Function.update ω i t (w, 0) = t from Function.update_self ..]
  have mC : ∀ p, MeasurableSet (C inc R k t p) := fun p =>
    (measurableSet_le (measurable_pi_apply _) measurable_const).inter (measurable_E _ _ _)
  have depC : ∀ p, Dep (C inc R k t p) (coords (supp inc k p.2 (some p.1))) := by
    intro p ω ω' h
    refine and_congr ?_ (E_dep _ _ _ ω ω' h)
    simp only [Set.mem_setOf_eq]
    rw [h (p.2, 0) (mem_supp_self (inc := inc) _ _ _)]
  have mok : MeasurableSet okset := by
    have hm : Measurable fun ω : W × Fin 2 → ℝ => Function.update ω i t :=
      (measurable_update_pair i).comp (measurable_prodMk_left (x := t))
    exact hm (measurable_ok w)
  have depok : Dep okset (coords {w}) := by
    intro ω ω' h
    refine ok_dep _ _ w fun j => ?_
    by_cases hj : (w, j) = i
    · rw [hj, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact h (w, j) (by simp [coords])
  have hsplit : μ (W × Fin 2) (okset ∩ ⋂ p ∈ children inc w g, (C inc R k t p)ᶜ) =
      μ (W × Fin 2) okset * ∏ p ∈ children inc w g, μ (W × Fin 2) (C inc R k t p)ᶜ := by
    rw [indep_two (S := coords {w}) depok ?_ mok
      ((children inc w g).measurableSet_biInter fun p _ => (mC p).compl)]
    · rw [indep_family (fun p => (C inc R k t p)ᶜ) (fun p => coords (supp inc k p.2 (some p.1)))]
      · exact fun p _ ω ω' h => not_congr (depC p ω ω' h)
      · exact fun p _ => (mC p).compl
      · intro p hp q hq hpq
        have := supp_disjoint hg hk hp hq hpq
        rw [Set.disjoint_left]
        intro z hz hz'
        exact disjoint_left.1 this hz hz'
    · intro ω ω' h
      simp only [Set.mem_iInter]
      refine forall₂_congr fun p hp => not_congr (depC p ω ω' fun q hq => h q ?_)
      intro hq'
      have hqw : q.1 = w := by simpa [coords] using hq'
      exact not_mem_supp hg hk hp (hqw ▸ hq)
  unfold P cond
  rw [← hi, hset, measureReal_def, hsplit, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 1
  · exact ok_prob w ht
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [← measureReal_def, probReal_compl_eq_one_sub (mC p)]
    congr 1
    exact measureReal_le_inter (measurable_E _ _ _) (p.2, 0) ht

/-! ## The bounds -/

theorem card_children (h5 : ∀ e, (inc e).card = 5) (w : W) (g : Option I)
    (hwg : ∀ e, g = some e → w ∈ inc e) :
    (children inc w g).card =
      4 * ((univ.filter fun e => w ∈ inc e).filter fun e => some e ≠ g).card := by
  set F := (univ.filter fun e => w ∈ inc e).filter fun e => some e ≠ g with hF
  have h : (children inc w g).card = ∑ f ∈ F, ((inc f).erase w).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun q => (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := mem_children.1 hp
      simp [hF, h1, h2, h3, h4]
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, hF, mem_filter, mem_univ, true_and,
        mem_erase] at hq
      exact mem_children.2 ⟨hq.1.1, hq.1.2, hq.2.2, hq.2.1⟩
    · intro p _; rfl
    · intro q _; rfl
  rw [h, Finset.sum_congr rfl (g := fun _ => 4), Finset.sum_const, smul_eq_mul, mul_comm]
  intro f hf
  simp only [hF, mem_filter, mem_univ, true_and] at hf
  rw [card_erase_of_mem hf.1, h5]

variable (h5 : ∀ e, (inc e).card = 5)
  (h4 : ∀ w ∈ R, (univ.filter fun e => w ∈ inc e).card = 4)
  (h1 : ∀ w, w ∉ R → (univ.filter fun e => w ∈ inc e).card = 1)

include h5 h4 h1

theorem P_bounds (hg : NoCycle inc) [Nonempty I] :
    ∀ k ≤ 4, ∀ (w : W) (e : I), w ∈ inc e → ∀ t ∈ Set.Icc (0:ℝ) 1,
      (Even k → P inc R k w (some e) t ≤ r k t ^ 12) ∧
      (Odd k → r k t ^ 12 ≤ P inc R k w (some e) t) := by
  intro k
  induction k with
  | zero =>
    intro _ w e hwe t ht
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [P_zero w _ ht, okP]
    have hr := r_mem 4 t ht
    split_ifs
    · simp [r]
    · simpa [r] using pow_le_one₀ hr.1 hr.2
  | succ k ih =>
    intro hk w e hwe t ht
    have hwg : ∀ e', some e = some e' → w ∈ inc e' := fun e' h => Option.some.inj h ▸ hwe
    have hcard := card_children h5 w (some e) hwg
    have hfilter : ((univ.filter fun f => w ∈ inc f).filter fun f => some f ≠ some e) =
        (univ.filter fun f => w ∈ inc f).erase e := by
      ext f; simp [and_comm]
    rw [hfilter, card_erase_of_mem (by simp [hwe])] at hcard
    rw [P_succ hg (by omega) w _ ht]
    by_cases hw : w ∈ R
    swap
    · rw [h1 w hw] at hcard
      rw [card_eq_zero.1 (by omega : (children inc w (some e)).card = 0), prod_empty, mul_one,
        okP, if_neg hw]
      have h := r_four hk ht
      exact ⟨fun hk' => pow_le_pow_left₀ (r_mem 4 t ht).1 (h.1 hk') 12,
        fun hk' => pow_le_pow_left₀ (r_mem _ t ht).1 (h.2 hk') 12⟩
    rw [h4 w hw] at hcard
    rw [okP, if_pos hw, one_mul]
    have hcard' : (children inc w (some e)).card = 12 := by omega
    have hfac : ∀ p ∈ children inc w (some e),
        0 ≤ 1 - ∫ u in (0:ℝ)..t, P inc R k p.2 (some p.1) u := by
      intro p _
      unfold P
      rw [← measureReal_le_inter (measurable_E _ _ _) (p.2, 0) ht]
      exact sub_nonneg.2 measureReal_le_one
    have hint : ∀ p : I × W, IntervalIntegrable (P inc R k p.2 (some p.1)) volume 0 t := fun p =>
      intervalIntegrable_cond (measurable_E _ _ _) _ _ _
    have hrint : IntervalIntegrable (fun u => r k u ^ 12) volume 0 t :=
      ((r_continuous k).pow 12).intervalIntegrable _ _
    have hr : r (k + 1) t = 1 - ∫ u in (0:ℝ)..t, r k u ^ 12 := rfl
    have hconst : r (k + 1) t ^ 12 = ∏ _p ∈ children inc w (some e), r (k + 1) t := by
      rw [prod_const, hcard']
    have hb : ∀ p ∈ children inc w (some e), ∀ u ∈ Set.Icc (0:ℝ) t,
        (Even k → P inc R k p.2 (some p.1) u ≤ r k u ^ 12) ∧
        (Odd k → r k u ^ 12 ≤ P inc R k p.2 (some p.1) u) := fun p hp u hu =>
      ih (by omega) p.2 p.1 (mem_children.1 hp).2.2.1 u ⟨hu.1, hu.2.trans ht.2⟩
    constructor
    · intro heven
      have hodd : Odd k := Nat.not_even_iff_odd.1 (Nat.even_add_one.1 heven)
      rw [hconst]
      refine prod_le_prod₀ hfac fun p hp => ?_
      rw [hr]
      exact sub_le_sub_left (intervalIntegral.integral_mono_on ht.1 hrint (hint p)
        fun u hu => (hb p hp u hu).2 hodd) 1
    · intro hodd
      have heven : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd h.add_one (Nat.not_even_iff_odd.2 hodd)
      rw [hconst]
      refine prod_le_prod₀ (fun _ _ => (r_mem _ t ht).1) fun p hp => ?_
      rw [hr]
      exact sub_le_sub_left (intervalIntegral.integral_mono_on ht.1 (hint p) hrint
        fun u hu => (hb p hp u hu).1 heven) 1

theorem root_bound (hg : NoCycle inc) [Nonempty I] {w : W} (hw : w ∈ R) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : r 5 t ^ 16 ≤ P inc R 5 w none t := by
  have hcard := card_children h5 w none (by simp)
  have hfilter : ((univ.filter fun f => w ∈ inc f).filter fun f => some f ≠ none) =
      (univ.filter fun f => w ∈ inc f) := by
    ext f; simp
  rw [hfilter, h4 w hw] at hcard
  rw [P_succ hg le_rfl w none ht, okP, if_pos hw, one_mul]
  have hconst : r 5 t ^ 16 = ∏ _p ∈ children inc w none, r 5 t := by
    rw [prod_const, hcard]
  rw [hconst]
  refine prod_le_prod₀ (fun _ _ => (r_mem _ t ht).1) fun p hp => ?_
  have hr : r 5 t = 1 - ∫ u in (0:ℝ)..t, r 4 u ^ 12 := rfl
  rw [hr]
  refine sub_le_sub_left (intervalIntegral.integral_mono_on ht.1
    (intervalIntegrable_cond (measurable_E _ _ _) _ _ _)
    (((r_continuous 4).pow 12).intervalIntegrable _ _) fun u hu => ?_) 1
  exact (P_bounds h5 h4 h1 hg 4 le_rfl p.2 p.1 (mem_children.1 hp).2.2.1 u
    ⟨hu.1, hu.2.trans ht.2⟩).1 (by decide)

theorem event_prob (hg : NoCycle inc) [Nonempty I] {w : W} (hw : w ∈ R) :
    (1:ℝ) / 8 < (μ (W × Fin 2)).real (E inc R 5 w none) := by
  rw [measureReal_eq_integral_cond (measurable_E _ _ _) (w, 0), ν, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  refine one_eighth_lt_integral.trans_le (intervalIntegral.integral_mono_on zero_le_one
    (((r_continuous 5).pow 16).intervalIntegrable _ _)
    (intervalIntegrable_cond (measurable_E _ _ _) _ _ _) fun t ht => ?_)
  exact root_bound h5 h4 h1 hg hw ht

/-- **The large independent set.** -/
theorem exists_indep_girth (hg : NoCycle inc) (hR : R.Nonempty) :
    ∃ X ⊆ R, R.card < 8 * X.card ∧ ∀ u ∈ X, ∀ w ∈ X, ¬ Adj inc u w := by
  classical
  have hI : Nonempty I := by
    obtain ⟨w, hw⟩ := hR
    have : (univ.filter fun e => w ∈ inc e).Nonempty := card_pos.1 (by rw [h4 w hw]; omega)
    exact ⟨this.choose⟩
  set f : (W × Fin 2 → ℝ) → ℝ := fun ω => ∑ w ∈ R, (E inc R 5 w none).indicator 1 ω with hf
  have hint : ∀ w, Integrable ((E inc R 5 w none).indicator (1 : (W × Fin 2 → ℝ) → ℝ))
      (μ (W × Fin 2)) := fun w => (integrable_const (1:ℝ)).indicator (measurable_E _ _ _)
  have hfint : Integrable f (μ (W × Fin 2)) := integrable_finsetSum _ fun w _ => hint w
  have hsum : (R.card : ℝ) / 8 < ∫ ω, f ω ∂μ (W × Fin 2) := by
    have e : (R.card : ℝ) / 8 = ∑ _w ∈ R, (1:ℝ) / 8 := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [hf, integral_finsetSum _ fun w _ => hint w, e]
    refine sum_lt_sum_of_nonempty hR fun w hw => ?_
    rw [integral_indicator_one (measurable_E _ _ _)]
    exact event_prob h5 h4 h1 hg hw
  have hae : ∀ᵐ ω ∂μ (W × Fin 2), Function.Injective fun w => ω (w, 0) := by
    have : ∀ᵐ ω ∂μ (W × Fin 2), ∀ q : W × W, q.1 ≠ q.2 → ω (q.1, 0) ≠ ω (q.2, 0) := by
      rw [ae_all_iff]
      intro q
      by_cases h : q.1 = q.2
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      have h0 := measure_eq_coord (ι := W × Fin 2) (i := (q.1, 0)) (j := (q.2, 0)) (by simpa using h)
      have : ∀ᵐ ω ∂μ (W × Fin 2), ω (q.1, 0) ≠ ω (q.2, 0) := by
        rw [ae_iff]
        simpa using h0
      exact this.mono fun _ h _ => h
    refine this.mono fun ω h a b hab => ?_
    by_contra hne
    exact h (a, b) hne hab
  obtain ⟨ω, hinj, hω⟩ : ∃ ω : W × Fin 2 → ℝ, (Function.Injective fun w => ω (w, 0)) ∧
      (R.card : ℝ) / 8 < f ω := by
    by_contra hcon
    push Not at hcon
    have hle : ∫ ω, f ω ∂μ (W × Fin 2) ≤ ∫ _ω, (R.card : ℝ) / 8 ∂μ (W × Fin 2) :=
      integral_mono_ae hfint (integrable_const _) (hae.mono fun ω h => hcon ω h)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact absurd hsum (not_lt.2 hle)
  obtain ⟨X, hX⟩ := exists_greedy (inc := inc) (R := R) ω hinj
  set Y := R.filter fun w => Ev inc R ω 5 w none with hY
  have hYX : ∀ w ∈ Y, w ∈ X := by
    intro w hw
    exact (parity (inc := inc) (R := R) ω hinj X hX 5 w none (by simp)).2 (by decide)
      (mem_filter.1 hw).2 (by simp)
  have hfY : f ω = Y.card := by
    rw [hf, hY, card_filter]
    push_cast
    refine sum_congr rfl fun w _ => ?_
    simp [Set.indicator_apply, E]
  refine ⟨Y, filter_subset _ _, ?_, fun u hu w hw hadj => ?_⟩
  · rw [hfY] at hω
    have : (R.card : ℝ) < 8 * Y.card := by linarith
    exact_mod_cast this
  · have hu' := hYX u hu
    have hw' := hYX w hw
    have hne : ω (u, 0) ≠ ω (w, 0) := fun h => hadj.1 (hinj h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ((hX w).1 hw').2 u hadj h hu'
    · obtain ⟨hne', e, h1', h2'⟩ := hadj
      exact ((hX u).1 hu').2 w ⟨hne'.symm, e, h2', h1'⟩ h hw'

end Hypergraph.Greedy
