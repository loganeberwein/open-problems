/-
  `SideInequality` from the bound for one side: rotations and reflections of the square, the zero
  tilt as a limit, and the four sides of the box.
-/
import SquareCover.Layer.Side.Geometry
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace SquareCover.Layer.Side

open MeasureTheory Set

theorem seg_preimage (w : ℕ) (a b : ℝ) {f : ℝ → ℝ × ℝ} {g : ℝ × ℝ → ℝ × ℝ} (hf : Measurable f)
    (hg : Measurable g) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    seg w a b f (g ⁻¹' A) = seg w a b (fun t => g (f t)) A := by
  have e : (fun t => g (f t)) = g ∘ f := rfl
  rw [seg, seg, _root_.smul_apply, _root_.smul_apply, Measure.map_apply hf (hg hA), e,
    Measure.map_apply (hg.comp hf) hA, preimage_comp]

/-! ### Symmetries of the square -/

theorem sq_quarter (z : ℝ × ℝ) (c s : ℝ) : openSq 1 z c s = openSq 1 z s (-c) := by
  ext p
  have e1 : uc z s (-c) p = -vc z c s p := by unfold uc vc; ring
  have e2 : vc z s (-c) p = uc z c s p := by unfold uc vc; ring
  simp only [openSq, mem_ofPred_eq, e1, e2, abs_neg, and_comm]

def negX (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

theorem negX_measurable : Measurable negX := (measurable_fst.neg).prodMk measurable_snd

theorem negX_sq (z : ℝ × ℝ) (c s : ℝ) : negX ⁻¹' openSq 1 z c s = openSq 1 (-z.1, z.2) s c := by
  ext p
  have e1 : uc (-z.1, z.2) s c p = vc z c s (negX p) := by unfold uc vc negX; ring
  have e2 : vc (-z.1, z.2) s c p = uc z c s (negX p) := by unfold uc vc negX; ring
  simp only [openSq, mem_preimage, mem_ofPred_eq, e1, e2, and_comm]

theorem negX_volume : MeasurePreserving negX volume volume := by
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  rw [Measure.volume_eq_prod]
  exact this

theorem mu_negX {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : mu (negX ⁻¹' A) = mu A := by
  have mA := negX_measurable hA
  have half : MeasurableSet {p : ℝ × ℝ | (3 / 2 : ℝ) ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have V : nuV (negX ⁻¹' A) = nuV A := by
    rw [nuV, Measure.sum_apply _ mA, Measure.sum_apply _ hA]
    rw [← (Equiv.neg ℤ).tsum_eq fun x : ℤ =>
      (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), t)).sum A]
    refine tsum_congr fun x => ?_
    rw [list_apply, list_apply]
    refine congrArg _ (List.map_congr_left fun d _ => ?_)
    rw [seg_preimage _ _ _ (f := fun t => ((x : ℝ), t)) (measurable_const.prodMk measurable_id)
      negX_measurable hA]
    simp only [negX, Equiv.neg_apply, Int.cast_neg]
  have H : nuH (negX ⁻¹' A) = nuH A := by
    rw [nuH, list_apply, list_apply]
    refine congrArg _ (List.map_congr_left fun d _ => ?_)
    rw [_root_.smul_apply, _root_.smul_apply]
    have m : Measurable fun t : ℝ => ((t, (d.1 : ℝ) / 4) : ℝ × ℝ) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_apply m mA, Measure.map_apply m hA]
    congr 1
    exact Measure.measure_preimage_neg volume ((fun t : ℝ => ((t, (d.1 : ℝ) / 4) : ℝ × ℝ)) ⁻¹' A)
  have Ar : volume.restrict {p : ℝ × ℝ | (3 / 2 : ℝ) ≤ p.2} (negX ⁻¹' A)
      = volume.restrict {p : ℝ × ℝ | (3 / 2 : ℝ) ≤ p.2} A := by
    rw [Measure.restrict_apply mA, Measure.restrict_apply hA]
    exact negX_volume.measure_preimage (hA.inter half).nullMeasurableSet
  rw [mu, nu, _root_.add_apply, _root_.add_apply, _root_.add_apply, _root_.add_apply, V, H, Ar]

/-! ### All tilts -/

theorem mu_all (H : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 < s → s ≤ c →
    mu (openSq 1 z c s) ≤ 1) (z : ℝ × ℝ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    mu (openSq 1 z c s) ≤ 1 := by
  -- zero tilt
  have zero : ∀ z : ℝ × ℝ, mu (openSq 1 z 1 0) ≤ 1 := by
    intro z
    set τ := fun n : ℕ => 1 / ((n : ℝ) + 3) with hτ
    set cs := fun n => (1 - τ n ^ 2) / (1 + τ n ^ 2) with hcs
    set sn := fun n => 2 * τ n / (1 + τ n ^ 2) with hsn
    have tl : Filter.Tendsto τ Filter.atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
      refine this.congr fun n => ?_
      simp only [hτ, Function.comp_apply]
      push_cast; ring
    have lc : Filter.Tendsto cs Filter.atTop (nhds 1) := by
      have : Filter.Tendsto cs Filter.atTop (nhds ((1 - 0 ^ 2) / (1 + 0 ^ 2))) :=
        ((tl.pow 2).const_sub 1).div ((tl.pow 2).const_add 1) (by norm_num)
      simpa using this
    have ls : Filter.Tendsto sn Filter.atTop (nhds 0) := by
      have : Filter.Tendsto sn Filter.atTop (nhds (2 * 0 / (1 + 0 ^ 2))) :=
        (tl.const_mul 2).div ((tl.pow 2).const_add 1) (by norm_num)
      simpa using this
    have each : ∀ n, mu (openSq 1 z (cs n) (sn n)) ≤ 1 := by
      intro n
      have t0 : 0 < τ n := by simp only [hτ]; positivity
      have t3 : τ n ≤ 1 / 3 := by
        simp only [hτ]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have d : 0 < 1 + τ n ^ 2 := by positivity
      refine H z _ _ ?_ (by simp only [hsn]; positivity) ?_
      · simp only [hcs, hsn]; field_simp; ring
      · simp only [hcs, hsn]
        exact div_le_div_of_nonneg_right (by nlinarith) d.le
    set B := fun N => ⋂ n ∈ {n | N ≤ n}, openSq 1 z (cs n) (sn n) with hB
    have mono : Monotone B := by
      intro a b ab p hp
      simp only [hB, mem_iInter, mem_ofPred_eq] at hp ⊢
      exact fun n hn => hp n (ab.trans hn)
    have sub : openSq 1 z 1 0 ⊆ ⋃ N, B N := by
      intro p hp
      obtain ⟨a, b⟩ := hp
      have tu : Filter.Tendsto (fun n => |uc z (cs n) (sn n) p|) Filter.atTop (nhds |uc z 1 0 p|) :=
        ((lc.const_mul (p.1 - z.1)).add (ls.const_mul (p.2 - z.2))).abs
      have tv : Filter.Tendsto (fun n => |vc z (cs n) (sn n) p|) Filter.atTop (nhds |vc z 1 0 p|) :=
        ((ls.const_mul (-(p.1 - z.1))).add (lc.const_mul (p.2 - z.2))).abs
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        ((tu.eventually_lt_const a).and (tv.eventually_lt_const b))
      refine mem_iUnion.2 ⟨N, ?_⟩
      simp only [hB, mem_iInter, mem_ofPred_eq]
      exact fun n hn => hN n hn
    refine (measure_mono sub).trans ?_
    rw [mono.measure_iUnion]
    refine iSup_le fun N => (measure_mono ?_).trans (each N)
    exact biInter_subset_of_mem (show N ∈ {n | N ≤ n} from le_refl N)
  -- first quadrant
  have quad : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ c → 0 ≤ s →
      mu (openSq 1 z c s) ≤ 1 := by
    have low : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → 0 ≤ s → s ≤ c →
        mu (openSq 1 z c s) ≤ 1 := by
      intro z c s h s0 sc
      rcases s0.lt_or_eq with p | p
      · exact H z c s h p sc
      have c1 : c = 1 := by
        rw [← p] at h sc
        have : (c - 1) * (c + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with e | e <;> linarith
      rw [c1, ← p]; exact zero z
    intro z c s h c0 s0
    rcases le_total s c with sc | cs
    · exact low z c s h s0 sc
    rw [← mu_negX (openSq_measurable _ _ _ _), negX_sq]
    exact low _ s c (by rw [add_comm]; exact h) c0 cs
  rcases le_total 0 c with c0 | c0 <;> rcases le_total 0 s with s0 | s0
  · exact quad z c s h c0 s0
  · rw [sq_quarter, sq_quarter z s, sq_quarter z (-c), neg_neg]
    exact quad z (-s) c (by rw [neg_sq, add_comm]; exact h) (neg_nonneg.2 s0) c0
  · rw [sq_quarter]
    exact quad z s (-c) (by rw [neg_sq, add_comm]; exact h) s0 (neg_nonneg.2 c0)
  · rw [sq_quarter, sq_quarter z s]
    exact quad z (-c) (-s) (by rw [neg_sq, neg_sq]; exact h) (neg_nonneg.2 c0) (neg_nonneg.2 s0)

/-! ### The four sides -/

/-- A symmetry of the box `[0,k]²`. -/
structure Sym (k : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  mp : MeasurePreserving ψ volume volume
  sq : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
    ∃ z' c' s', c' ^ 2 + s' ^ 2 = 1 ∧ ψ ⁻¹' openSq 1 z c s = openSq 1 z' c' s'
  patch : ∀ p, ψ p ∈ patches k ↔ p ∈ patches k
  box : ∀ p, ψ p ∈ box k ↔ p ∈ box k

def flipX (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (k - p.1, p.2)
def flipY (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, k - p.2)

theorem refl_flip (σ : Bool) (k x : ℝ) : refl σ k (k - x) = refl (!σ) k x := by
  cases σ <;> simp [refl]

theorem mem_flip_box (k x : ℝ) : k - x ∈ Icc (0 : ℝ) k ↔ x ∈ Icc (0 : ℝ) k := by
  simp only [mem_Icc]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem sym_id (k : ℝ) : Sym k id :=
  ⟨MeasurePreserving.id _, fun z c s h => ⟨z, c, s, h, rfl⟩, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem sym_flipX (k : ℝ) : Sym k (flipX k) := by
  refine ⟨?_, fun z c s h => ⟨(k - z.1, z.2), -c, s, by rw [neg_sq]; exact h, ?_⟩, fun p => ?_,
    fun p => ?_⟩
  · have := (Measure.measurePreserving_sub_left (volume : Measure ℝ) k).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [Measure.volume_eq_prod]
    exact this
  · ext p
    have e1 : uc (k - z.1, z.2) (-c) s p = uc z c s (flipX k p) := by unfold uc flipX; ring
    have e2 : vc (k - z.1, z.2) (-c) s p = -vc z c s (flipX k p) := by unfold vc flipX; ring
    simp only [openSq, mem_preimage, mem_ofPred_eq, e1, e2, abs_neg]
  · simp only [patches, mem_ofPred_eq, flipX, refl_flip]
    constructor <;> rintro ⟨σ, τ, a, b⟩ <;> exact ⟨!σ, τ, by simpa using a, b⟩
  · simp only [box, mem_prod, flipX, mem_flip_box]

theorem sym_flipY (k : ℝ) : Sym k (flipY k) := by
  refine ⟨?_, fun z c s h => ⟨(z.1, k - z.2), c, -s, by rw [neg_sq]; exact h, ?_⟩, fun p => ?_,
    fun p => ?_⟩
  · have := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) k)
    rw [Measure.volume_eq_prod]
    exact this
  · ext p
    have e1 : uc (z.1, k - z.2) c (-s) p = uc z c s (flipY k p) := by unfold uc flipY; ring
    have e2 : vc (z.1, k - z.2) c (-s) p = -vc z c s (flipY k p) := by unfold vc flipY; ring
    simp only [openSq, mem_preimage, mem_ofPred_eq, e1, e2, abs_neg]
  · simp only [patches, mem_ofPred_eq, flipY, refl_flip]
    constructor <;> rintro ⟨σ, τ, a, b⟩ <;> exact ⟨σ, !τ, a, by simpa using b⟩
  · simp only [box, mem_prod, flipY, mem_flip_box]

theorem sym_swap (k : ℝ) : Sym k Prod.swap := by
  refine ⟨?_, fun z c s h => ⟨(z.2, z.1), s, c, by rw [add_comm]; exact h, ?_⟩, fun p => ?_,
    fun p => ?_⟩
  · rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  · ext p
    have e1 : uc (z.2, z.1) s c p = uc z c s p.swap := by
      unfold uc; simp only [Prod.fst_swap, Prod.snd_swap]; ring
    have e2 : vc (z.2, z.1) s c p = -vc z c s p.swap := by
      unfold vc; simp only [Prod.fst_swap, Prod.snd_swap]; ring
    simp only [openSq, mem_preimage, mem_ofPred_eq, e1, e2, abs_neg]
  · simp only [patches, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨σ, τ, a, b⟩ <;> exact ⟨τ, σ, b, a⟩
  · simp only [box, mem_prod, Prod.fst_swap, Prod.snd_swap, and_comm]

theorem Sym.comp {k : ℝ} {f g : ℝ × ℝ → ℝ × ℝ} (hf : Sym k f) (hg : Sym k g) :
    Sym k fun p => f (g p) := by
  refine ⟨hf.mp.comp hg.mp, fun z c s h => ?_, fun p => (hf.patch _).trans (hg.patch _),
    fun p => (hf.box _).trans (hg.box _)⟩
  obtain ⟨z1, c1, s1, h1, e1⟩ := hf.sq z c s h
  obtain ⟨z2, c2, s2, h2, e2⟩ := hg.sq z1 c1 s1 h1
  exact ⟨z2, c2, s2, h2, by rw [← e2, ← e1]; rfl⟩

/-- The segments along the side that `ψ` sends the bottom side to. -/
noncomputable def along (k : ℕ) (ψ : ℝ × ℝ → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (∑ x ∈ Finset.Icc 2 (k - 2),
      (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ψ ((x : ℝ), t)).sum)
  + (layerW.map fun d => seg d.2 2 (k - 2) fun t => ψ (t, (d.1 : ℝ) / 4)).sum

theorem sidePart_false (k : ℕ) : sidePart k false = along k id + along k Prod.swap := by
  have e : sidePart k false = (∑ x ∈ Finset.Icc 2 (k - 2),
      ((lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), t)).sum
      + (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => (t, (x : ℝ))).sum))
    + ((layerW.map fun d => seg d.2 2 (k - 2) fun t => (t, (d.1 : ℝ) / 4)).sum
      + (layerW.map fun d => seg d.2 2 (k - 2) fun t => ((d.1 : ℝ) / 4, t)).sum) := rfl
  rw [e, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem sidePart_true (k : ℕ) :
    sidePart k true = along k (flipY k) + along k (fun p => flipX k p.swap) := by
  have e : sidePart k true = (∑ x ∈ Finset.Icc 2 (k - 2),
      ((lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), (k : ℝ) - t)).sum
      + (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((k : ℝ) - t, (x : ℝ))).sum))
    + ((layerW.map fun d => seg d.2 2 (k - 2) fun t => (t, (k : ℝ) - (d.1 : ℝ) / 4)).sum
      + (layerW.map fun d => seg d.2 2 (k - 2) fun t => ((k : ℝ) - (d.1 : ℝ) / 4, t)).sum) := rfl
  rw [e, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem along_le (k : ℕ) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : Measurable ψ) {Q : Set (ℝ × ℝ)}
    (hQ : MeasurableSet Q) : along k ψ Q ≤ nu (ψ ⁻¹' Q) := by
  have mQ := hψ hQ
  rw [along, nu, _root_.add_apply, _root_.add_apply]
  refine add_le_add ?_ ?_
  · rw [_root_.sum_apply, nuV, Measure.sum_apply _ mQ]
    have inj : Function.Injective (fun x : ℕ => (x : ℤ)) := Nat.cast_injective
    refine le_trans (le_of_eq ?_) ((ENNReal.sum_le_tsum (Finset.Icc 2 (k - 2))).trans
      (ENNReal.tsum_comp_le_tsum_of_injective inj _))
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [list_apply, list_apply]
    refine congrArg _ (List.map_congr_left fun d _ => ?_)
    rw [seg_preimage _ _ _ (f := fun t => (((x : ℤ) : ℝ), t)) (measurable_const.prodMk measurable_id)
      hψ hQ]
    simp only [Int.cast_natCast]
  · rw [nuH, list_apply, list_apply]
    refine List.sum_le_sum fun d _ => ?_
    have m : Measurable fun t : ℝ => ((t, (d.1 : ℝ) / 4) : ℝ × ℝ) :=
      measurable_id.prodMk measurable_const
    rw [← seg_preimage _ _ _ m hψ hQ, seg, _root_.smul_apply, _root_.smul_apply]
    exact mul_le_mul_right (Measure.le_iff'.1 (Measure.map_mono Measure.restrict_le_self m) _) _

theorem along_zero (k : ℕ) (hk : 4 ≤ k) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : Sym (k : ℝ) ψ)
    (mψ : Measurable ψ) {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q)
    (h : ∀ p : ℝ × ℝ, p ∈ box (k : ℝ) → p.2 ≤ 3 / 2 → ψ p ∉ Q) :
    along k ψ Q = 0 := by
  have k4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have zero : ∀ (w : ℕ) (a b : ℝ) (f : ℝ → ℝ × ℝ), Measurable f →
      (∀ t ∈ Icc a b, f t ∈ box (k : ℝ) ∧ (f t).2 ≤ 3 / 2) →
      seg w a b (fun t => ψ (f t)) Q = 0 := by
    intro w a b f mf hf
    have m : Measurable fun t => ψ (f t) := mψ.comp mf
    have e : (fun t => ψ (f t)) ⁻¹' Q ∩ Icc a b = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨t1, t2⟩ := ht
      exact h _ (hf t t2).1 (hf t t2).2 t1
    rw [seg, _root_.smul_apply, Measure.map_apply m hQ, Measure.restrict_apply (m hQ), e,
      measure_empty, smul_zero]
  have lz : ∀ (l : List (ℕ × ℕ)) (F : ℕ × ℕ → Measure (ℝ × ℝ)), (∀ d ∈ l, F d Q = 0) →
      (l.map F).sum Q = 0 := by
    intro l F hF
    rw [list_apply]
    exact List.sum_eq_zero fun v hv => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
      exact hF d hd
  rw [along, _root_.add_apply, _root_.sum_apply, lz, add_zero]
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_Icc] at hx
    refine lz _ _ fun d hd => zero _ _ _ (fun t => ((x : ℝ), t))
      (measurable_const.prodMk measurable_id) fun t ht => ?_
    have a' : (d.1 : ℝ) ≤ 4 := by exact_mod_cast lineW_small d hd
    have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have x1 : (x : ℝ) ≤ k := by exact_mod_cast (show x ≤ k by omega)
    obtain ⟨t1, t2⟩ := ht
    exact ⟨⟨⟨x0, x1⟩, by linarith, by linarith⟩, by dsimp only; linarith⟩
  · intro d hd
    have a' : (d.1 : ℝ) ≤ 5 := by exact_mod_cast layerW_small d hd
    have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    refine zero _ _ _ (fun t => (t, (d.1 : ℝ) / 4)) (measurable_id.prodMk measurable_const)
      fun t ht => ?_
    obtain ⟨t1, t2⟩ := ht
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by dsimp only; linarith⟩

theorem corner_zero (k : ℕ) (σ τ : Bool) {Q : Set (ℝ × ℝ)} (hQ : MeasurableSet Q)
    (d : Disjoint Q (patches k)) : cornerPart k σ τ Q = 0 := by
  have out : ∀ (a b : ℝ), a ∈ Icc (0 : ℝ) 2 → b ∈ Icc (0 : ℝ) 2 →
      (refl σ k a, refl τ k b) ∉ Q := by
    intro a b ha hb hm
    have rr : ∀ (σ : Bool) (x : ℝ), refl σ k (refl σ k x) = x := by
      intro σ x; cases σ <;> simp [refl]
    exact disjoint_left.1 d hm ⟨σ, τ, by dsimp only; rw [rr]; exact ha, by dsimp only; rw [rr]; exact hb⟩
  have zero : ∀ (w : ℕ) (a b : ℝ) (f : ℝ → ℝ × ℝ), Measurable f → (∀ t ∈ Icc a b, f t ∉ Q) →
      seg w a b f Q = 0 := by
    intro w a b f mf hf
    have e : f ⁻¹' Q ∩ Icc a b = ∅ :=
      eq_empty_of_forall_notMem fun t ht => hf t ht.2 ht.1
    rw [seg, _root_.smul_apply, Measure.map_apply mf hQ, Measure.restrict_apply (mf hQ), e,
      measure_empty, smul_zero]
  have lz : ∀ (l : List (ℕ × ℕ × ℕ)) (F : ℕ × ℕ × ℕ → Measure (ℝ × ℝ)), (∀ d ∈ l, F d Q = 0) →
      (l.map F).sum Q = 0 := by
    intro l F hF
    rw [list_apply]
    exact List.sum_eq_zero fun v hv => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hv
      exact hF d hd
  have small : ∀ i : ℕ, i ≤ 7 → (i : ℝ) / 4 ∈ Icc (0 : ℝ) 2 := by
    intro i hi
    have : (i : ℝ) ≤ 7 := by exact_mod_cast hi
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have seg_in : ∀ i : ℕ, i ≤ 7 → ∀ t ∈ Icc ((i : ℝ) / 4) (((i : ℝ) + 1) / 4), t ∈ Icc (0 : ℝ) 2 := by
    intro i hi t ht
    have : (i : ℝ) ≤ 7 := by exact_mod_cast hi
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [cornerPart, _root_.add_apply, _root_.add_apply, lz, lz, lz, add_zero, add_zero]
  · intro e he
    obtain ⟨a, b⟩ := patchP_small e he
    rw [_root_.smul_apply, Measure.dirac_apply' _ hQ,
      indicator_of_notMem (out _ _ (small _ a) (small _ b)), smul_zero]
  · intro e he
    obtain ⟨a, b⟩ := patchH_small e he
    exact zero _ _ _ _ (measurable_const.prodMk (refl_measurable τ k))
      fun t ht => out _ _ (small _ b) (seg_in _ a t ht)
  · intro e he
    obtain ⟨a, b⟩ := patchH_small e he
    exact zero _ _ _ _ ((refl_measurable σ k).prodMk measurable_const)
      fun t ht => out _ _ (seg_in _ a t ht) (small _ b)

/-- **`SideInequality`** from the bound for lines plus area above `3/2`. -/
theorem sideInequality_of (H : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
    mu (openSq 1 z c s) ≤ 1) (k : ℕ) (hk : 6 ≤ k) : SideInequality k := by
  intro z c s hu dis
  have k6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
  set Q := openSq 1 z c s with hQ
  have mQ : MeasurableSet Q := openSq_measurable _ _ _ _
  set inner := Icc (3 / 2 : ℝ) (k - 3 / 2) ×ˢ Icc (3 / 2 : ℝ) (k - 3 / 2) with hin
  have min_ : MeasurableSet inner := measurableSet_Icc.prod measurableSet_Icc
  -- the side the square comes near
  set Near := fun ψ : ℝ × ℝ → ℝ × ℝ =>
    ∃ p ∈ box (k : ℝ), p.2 ≤ 3 / 2 ∧ ψ p ∈ Q with hNear
  have not_near : ∀ ψ, Sym (k : ℝ) ψ → Measurable ψ → ¬ Near ψ → along k ψ Q = 0 := by
    intro ψ hψ mψ n
    exact along_zero k (by omega) hψ mψ mQ fun p a b c => n ⟨p, a, b, c⟩
  -- two adjacent sides
  have adj : ∀ φ : ℝ × ℝ → ℝ × ℝ, Sym (k : ℝ) φ → Near φ → Near (fun p => φ p.swap) → False := by
    intro φ hφ ⟨p, pb, p2, pQ⟩ ⟨q, qb, q2, qQ⟩
    obtain ⟨z', c', s', hu', e⟩ := hφ.sq z c s hu
    have p' : p ∈ openSq 1 z' c' s' := by rw [← e]; exact pQ
    have q' : q.swap ∈ openSq 1 z' c' s' := by rw [← e]; exact qQ
    obtain ⟨⟨p10, _⟩, p20, _⟩ := pb
    obtain ⟨⟨q10, _⟩, q20, _⟩ := qb
    obtain ⟨r, rQ, r1, r2⟩ := no_two_sides hu' p' q' p10 p20 p2 q20 q10 q2
    have rp : r ∈ patches (k : ℝ) := ⟨false, false, r1, r2⟩
    have rQ' : φ r ∈ Q := by
      have : r ∈ φ ⁻¹' Q := by rw [e]; exact rQ
      exact this
    exact disjoint_left.1 dis rQ' ((hφ.patch r).2 rp)
  -- two opposite sides
  have opp : ∀ p q : ℝ × ℝ, p ∈ Q → q ∈ Q → (p.2 + 3 ≤ q.2 ∨ p.1 + 3 ≤ q.1) → False := by
    intro p q hp hq h
    have d := dist_lt hu hp hq
    rcases h with h | h
    · nlinarith [sq_nonneg (p.1 - q.1)]
    · nlinarith [sq_nonneg (p.2 - q.2)]
  set ψ0 : ℝ × ℝ → ℝ × ℝ := id with h0
  set ψ1 : ℝ × ℝ → ℝ × ℝ := Prod.swap with h1
  set ψ2 : ℝ × ℝ → ℝ × ℝ := flipY k with h2
  set ψ3 : ℝ × ℝ → ℝ × ℝ := fun p => flipX k p.swap with h3
  have S0 : Sym (k : ℝ) ψ0 := sym_id _
  have S1 : Sym (k : ℝ) ψ1 := sym_swap _
  have S2 : Sym (k : ℝ) ψ2 := sym_flipY _
  have S3 : Sym (k : ℝ) ψ3 := (sym_flipX _).comp (sym_swap _)
  have M0 : Measurable ψ0 := measurable_id
  have M1 : Measurable ψ1 := measurable_swap
  have M2 : Measurable ψ2 := measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have M3 : Measurable ψ3 := (measurable_const.sub measurable_snd).prodMk measurable_fst
  have n01 : Near ψ0 → Near ψ1 → False := fun a b => adj id (sym_id _) a b
  have n02 : Near ψ0 → Near ψ2 → False := by
    rintro ⟨p, pb, p2, pQ⟩ ⟨q, _, q2, qQ⟩
    refine opp p (flipY k q) pQ qQ (Or.inl ?_)
    show p.2 + 3 ≤ (k : ℝ) - q.2
    linarith
  have n13 : Near ψ1 → Near ψ3 → False := by
    rintro ⟨p, _, p2, pQ⟩ ⟨q, _, q2, qQ⟩
    refine opp p.swap (flipX k q.swap) pQ qQ (Or.inr ?_)
    show p.2 + 3 ≤ (k : ℝ) - q.2
    linarith
  have n03 : Near ψ0 → Near ψ3 → False := by
    rintro ⟨p, pb, p2, pQ⟩ n3
    refine adj (flipX k) (sym_flipX _) ?_ n3
    refine ⟨flipX k p, (sym_flipX (k : ℝ)).box p |>.2 pb, p2, ?_⟩
    show flipX k (flipX k p) ∈ Q
    have : flipX k (flipX k p) = p := by simp [flipX]
    rw [this]; exact pQ
  have n21 : Near ψ2 → Near ψ1 → False := by
    rintro n2 ⟨p, pb, p2, pQ⟩
    refine adj (flipY k) (sym_flipY _) n2 ⟨flipX k p, (sym_flipX (k : ℝ)).box p |>.2 pb, p2, ?_⟩
    have e : flipY k (flipX k p).swap = p.swap := by simp [flipX, flipY, Prod.swap]
    show flipY k (flipX k p).swap ∈ Q
    rw [e]; exact pQ
  have n23 : Near ψ2 → Near ψ3 → False := by
    rintro ⟨p, pb, p2, pQ⟩ ⟨q, qb, q2, qQ⟩
    refine adj (fun p => flipY k (flipX k p)) ((sym_flipY _).comp (sym_flipX _))
      ⟨flipX k p, (sym_flipX (k : ℝ)).box p |>.2 pb, p2, ?_⟩
      ⟨flipX k q, (sym_flipX (k : ℝ)).box q |>.2 qb, q2, ?_⟩
    · have e : flipY k (flipX k (flipX k p)) = flipY k p := by simp [flipX]
      show flipY k (flipX k (flipX k p)) ∈ Q
      rw [e]; exact pQ
    · have e : flipY k (flipX k (flipX k q).swap) = flipX k q.swap := by
        simp [flipX, flipY, Prod.swap]
      show flipY k (flipX k (flipX k q).swap) ∈ Q
      rw [e]; exact qQ
  -- the bound
  have total : layer k Q = volume (Q ∩ inner)
      + (along k ψ0 Q + along k ψ1 Q + (along k ψ2 Q + along k ψ3 Q)) := by
    rw [layer, _root_.add_apply, _root_.add_apply, Measure.restrict_apply mQ, _root_.sum_apply,
      _root_.sum_apply]
    simp only [Fintype.sum_bool, _root_.add_apply, corner_zero k _ _ mQ dis, add_zero, zero_add,
      sidePart_false, sidePart_true]
    rw [add_comm (along k (flipY k) Q + _)]
  have one : ∀ ψ, Sym (k : ℝ) ψ → Measurable ψ → (∀ p, ψ p ∈ inner → (3 / 2 : ℝ) ≤ p.2) →
      volume (Q ∩ inner) + along k ψ Q ≤ 1 := by
    intro ψ hψ mψ high
    obtain ⟨z', c', s', hu', e⟩ := hψ.sq z c s hu
    have ar : volume (Q ∩ inner) ≤ volume.restrict {p : ℝ × ℝ | (3 / 2 : ℝ) ≤ p.2} (ψ ⁻¹' Q) := by
      rw [Measure.restrict_apply (mψ mQ),
        ← hψ.mp.measure_preimage (mQ.inter min_).nullMeasurableSet]
      exact measure_mono fun p hp => ⟨hp.1, high p hp.2⟩
    refine (add_le_add ar (along_le k mψ mQ)).trans ?_
    have := H z' c' s' hu'
    rw [← e, mu, _root_.add_apply] at this
    rwa [add_comm]
  have hi0 : ∀ p, ψ0 p ∈ inner → (3 / 2 : ℝ) ≤ p.2 := fun p hp => hp.2.1
  have hi1 : ∀ p, ψ1 p ∈ inner → (3 / 2 : ℝ) ≤ p.2 := fun p hp => hp.1.1
  have hi2 : ∀ p, ψ2 p ∈ inner → (3 / 2 : ℝ) ≤ p.2 := by
    intro p hp
    have : (k : ℝ) - p.2 ≤ k - 3 / 2 := hp.2.2
    linarith
  have hi3 : ∀ p, ψ3 p ∈ inner → (3 / 2 : ℝ) ≤ p.2 := by
    intro p hp
    have : (k : ℝ) - p.2 ≤ k - 3 / 2 := hp.1.2
    linarith
  rw [total]
  by_cases a0 : Near ψ0
  · rw [not_near ψ1 S1 M1 (n01 a0), not_near ψ2 S2 M2 (n02 a0), not_near ψ3 S3 M3 (n03 a0),
      add_zero, add_zero, add_zero]
    exact one ψ0 S0 M0 hi0
  by_cases a1 : Near ψ1
  · rw [not_near ψ0 S0 M0 a0, not_near ψ2 S2 M2 (fun a2 => n21 a2 a1), not_near ψ3 S3 M3 (n13 a1),
      zero_add, add_zero, add_zero]
    exact one ψ1 S1 M1 hi1
  by_cases a2 : Near ψ2
  · rw [not_near ψ0 S0 M0 a0, not_near ψ1 S1 M1 a1, not_near ψ3 S3 M3 (n23 a2), zero_add,
      zero_add, add_zero]
    exact one ψ2 S2 M2 hi2
  rw [not_near ψ0 S0 M0 a0, not_near ψ1 S1 M1 a1, not_near ψ2 S2 M2 a2, zero_add, zero_add,
    zero_add]
  exact one ψ3 S3 M3 hi3

end SquareCover.Layer.Side
