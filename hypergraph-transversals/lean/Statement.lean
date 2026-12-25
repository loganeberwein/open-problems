import Hypergraph5

/-!
# The headline statements, with the definitions they depend on

Read this file to see what is claimed. The definitions are restated here in full. Each theorem is
closed by the theorem of the same name in the project, applied to `H.orig`, the same vertex and
edge sets seen as the project's structure. The file compiles only if the restated definitions
agree with the ones used in the proofs.

    lake env lean Statement.lean
-/

set_option linter.unusedVariables false

namespace Statement

open Finset

/-- A 5-uniform hypergraph. `E` is a `Finset`: there are no repeated edges. -/
structure Hypergraph where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  subset : ∀ e ∈ E, e ⊆ V
  uniform : ∀ e ∈ E, e.card = 5

/-- A `k`-uniform hypergraph, again without repeated edges. -/
structure HypergraphK (k : ℕ) where
  V : Finset ℕ
  E : Finset (Finset ℕ)
  subset : ∀ e ∈ E, e ⊆ V
  uniform : ∀ e ∈ E, e.card = k

namespace Hypergraph

def orig (H : Hypergraph) : _root_.Hypergraph := ⟨H.V, H.E, H.subset, H.uniform⟩

/-- `T` meets every edge -/
def IsTransversal (H : Hypergraph) (T : Finset ℕ) : Prop :=
  T ⊆ H.V ∧ ∀ e ∈ H.E, (e ∩ T).Nonempty

instance (H : Hypergraph) : DecidablePred H.IsTransversal := fun T => by
  unfold IsTransversal; infer_instance

/-- the transversal number: the least size of a transversal -/
def τ (H : Hypergraph) : ℕ :=
  ((H.V.powerset.filter H.IsTransversal).image Finset.card).min'
    (H.orig.transversals_nonempty.image _)

def deg (H : Hypergraph) (v : ℕ) : ℕ := (H.E.filter (fun e => v ∈ e)).card

def maxDeg (H : Hypergraph) : ℕ := H.V.sup H.deg

/-- the number of vertices of degree 4 -/
def n4 (H : Hypergraph) : ℕ := (H.V.filter (fun v => H.deg v = 4)).card

/-- delete the vertex `v` and the edges containing it -/
def delV (H : Hypergraph) (v : ℕ) : Hypergraph where
  V := H.V.erase v
  E := H.E.filter (fun e => v ∉ e)
  subset := (H.orig.delV v).subset
  uniform := (H.orig.delV v).uniform

/-- delete the edge `e`, keeping every vertex -/
def delE (H : Hypergraph) (e : Finset ℕ) : Hypergraph where
  V := H.V
  E := H.E.erase e
  subset := (H.orig.delE e).subset
  uniform := (H.orig.delE e).uniform

def Critical (H : Hypergraph) : Prop := ∀ e ∈ H.E, (H.delE e).τ < H.τ

def Linked (H : Hypergraph) (u w : ℕ) : Prop := ∃ e ∈ H.E, u ∈ e ∧ w ∈ e

open Classical in
noncomputable def compOf (H : Hypergraph) (v : ℕ) : Finset ℕ :=
  H.V.filter (fun w => Relation.ReflTransGen H.Linked v w)

/-- exactly one component (so the empty hypergraph is not connected) -/
def Connected (H : Hypergraph) : Prop := (H.V.image H.compOf).card = 1

/-- the vertices of degree at least 4 -/
def Q (H : Hypergraph) : Finset ℕ := H.V.filter fun v => 4 ≤ H.deg v

/-- the vertices of `Q` form no Berge triangle -/
def NoTriangle (H : Hypergraph) : Prop :=
  ∀ x ∈ H.Q, ∀ y ∈ H.Q, ∀ z ∈ H.Q, x ≠ y → y ≠ z → x ≠ z →
    ∀ e₁ ∈ H.E, ∀ e₂ ∈ H.E, ∀ e₃ ∈ H.E, x ∈ e₁ → y ∈ e₁ → y ∈ e₂ → z ∈ e₂ →
      x ∈ e₃ → z ∈ e₃ → e₁ = e₂ ∨ e₂ = e₃ ∨ e₁ = e₃

/-- `Q` spans no Berge cycle of length 2 to 10 -/
def GirthQ (H : Hypergraph) : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ 10 → ∀ (v : ℕ → ℕ) (e : ℕ → Finset ℕ),
    Set.InjOn v (Set.Iio ℓ) → Set.InjOn e (Set.Iio ℓ) →
    (∀ i < ℓ, v i ∈ H.Q ∧ e i ∈ H.E ∧ v i ∈ e i ∧ v ((i + 1) % ℓ) ∈ e i) → False

/-- no edge contains two vertices of degree at least 4 -/
def NoTwoBig (H : Hypergraph) : Prop :=
  ∀ e ∈ H.E, ∀ x ∈ e, ∀ y ∈ e, 4 ≤ H.deg x → 4 ≤ H.deg y → x = y

open Classical in
/-- every vertex of degree at least 4 shares an edge with at most 3 others of degree at least 4 -/
def FewBig (H : Hypergraph) : Prop :=
  ∀ v ∈ H.V, 4 ≤ H.deg v → (H.V.filter fun w => w ≠ v ∧ 4 ≤ H.deg w ∧ H.Linked v w).card ≤ 3

end Hypergraph

namespace HypergraphK

variable {k : ℕ}

def orig (H : HypergraphK k) : _root_.HypergraphK k := ⟨H.V, H.E, H.subset, H.uniform⟩

def IsTransversal (H : HypergraphK k) (T : Finset ℕ) : Prop :=
  T ⊆ H.V ∧ ∀ e ∈ H.E, (e ∩ T).Nonempty

instance (H : HypergraphK k) : DecidablePred H.IsTransversal := fun T => by
  unfold IsTransversal; infer_instance

/-- the transversal number (`H.V.card` is added so that the set is nonempty when `k = 0`) -/
def τ (H : HypergraphK k) : ℕ :=
  (insert H.V.card ((H.V.powerset.filter H.IsTransversal).image Finset.card)).min'
    (Finset.insert_nonempty _ _)

def deg (H : HypergraphK k) (v : ℕ) : ℕ := (H.E.filter (fun e => v ∈ e)).card

def IsRegular (H : HypergraphK k) (d : ℕ) : Prop := ∀ v ∈ H.V, H.deg v = d

end HypergraphK

/-! ## The constants -/

/-- the values `τ/n` over 3-regular 5-uniform hypergraphs; `θ₃,₅` is their supremum -/
def ratios3 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 3) ∧ r = (H.τ : ℝ) / H.V.card}

def ratios4 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 4) ∧ r = (H.τ : ℝ) / H.V.card}

def ratios37 : Set ℝ :=
  {r | ∃ H : HypergraphK 7, H.V.Nonempty ∧ H.IsRegular 3 ∧ r = H.τ / H.V.card}

/-- the Erdős–Tuza constant `c₅ = sup τ/(n+m)` -/
noncomputable def c5 : ℝ :=
  sSup {r | ∃ H : Hypergraph, H.V.Nonempty ∧ r = (H.τ : ℝ) / (H.V.card + H.E.card)}

/-- `q` is an asymptotic upper constant for connected hypergraphs -/
def Admissible (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ H : Hypergraph, H.Connected → N ≤ H.V.card + H.E.card →
    (H.τ : ℝ) ≤ (q + ε) * (H.V.card + H.E.card)

noncomputable def q5 : ℝ := sInf {q | Admissible q}

/-! ## The restated constants are the project's -/

theorem forall_iff {P : _root_.Hypergraph → Prop} :
    (∀ H : Hypergraph, P H.orig) ↔ ∀ H, P H :=
  ⟨fun h H => h ⟨H.V, H.E, H.subset, H.uniform⟩, fun h H => h H.orig⟩

theorem exists_iff {P : _root_.Hypergraph → Prop} :
    (∃ H : Hypergraph, P H.orig) ↔ ∃ H, P H :=
  ⟨fun ⟨H, h⟩ => ⟨H.orig, h⟩, fun ⟨H, h⟩ => ⟨⟨H.V, H.E, H.subset, H.uniform⟩, h⟩⟩

theorem existsK_iff {k : ℕ} {P : _root_.HypergraphK k → Prop} :
    (∃ H : HypergraphK k, P H.orig) ↔ ∃ H, P H :=
  ⟨fun ⟨H, h⟩ => ⟨H.orig, h⟩, fun ⟨H, h⟩ => ⟨⟨H.V, H.E, H.subset, H.uniform⟩, h⟩⟩

theorem ratios3_eq : ratios3 = _root_.Hypergraph.ratios3 :=
  Set.ext fun _ => exists_iff (P := fun H => H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 3) ∧ _ = (H.τ : ℝ) / H.V.card)

theorem ratios4_eq : ratios4 = _root_.Hypergraph.ratios4 :=
  Set.ext fun _ => exists_iff (P := fun H => H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 4) ∧ _ = (H.τ : ℝ) / H.V.card)

theorem ratios37_eq : ratios37 = _root_.HypergraphK.ratios37 :=
  Set.ext fun _ => existsK_iff (P := fun H => H.V.Nonempty ∧ H.IsRegular 3 ∧ _ = (H.τ : ℝ) / H.V.card)

theorem c5_eq : c5 = _root_.Hypergraph.c5 :=
  congrArg sSup (Set.ext fun _ => exists_iff (P := fun H => H.V.Nonempty ∧ _ = (H.τ : ℝ) / (H.V.card + H.E.card)))

theorem admissible_iff (q : ℝ) : Admissible q ↔ _root_.Hypergraph.Admissible q :=
  forall_congr' fun _ => forall_congr' fun _ => exists_congr fun N =>
    forall_iff (P := fun H => H.Connected → N ≤ H.V.card + H.E.card → (H.τ : ℝ) ≤ (q + _) * (H.V.card + H.E.card))

theorem q5_eq : q5 = _root_.Hypergraph.q5 :=
  congrArg sInf (Set.ext admissible_iff)

/-! ## 5-uniform: upper bounds -/

theorem theorem1 (H : Hypergraph) : 18 * H.τ ≤ 3 * H.V.card + 4 * H.E.card :=
  _root_.Hypergraph.theorem1 H.orig

theorem corollary1 (H : Hypergraph) (hΔ : H.maxDeg ≤ 3) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card :=
  _root_.Hypergraph.corollary1 H.orig hΔ

/-- `τ ≤ n/5 + m/6` for maximum degree 3 -/
theorem west_bound_five (H : Hypergraph) (hΔ : H.maxDeg ≤ 3) :
    30 * H.τ ≤ 6 * H.V.card + 5 * H.E.card :=
  _root_.Hypergraph.west_bound_five H.orig hΔ

theorem eightyFive (H : Hypergraph) : 85 * H.τ ≤ 18 * H.V.card + 14 * H.E.card :=
  _root_.Hypergraph.eightyFive H.orig

theorem theoremD (H : Hypergraph) : 288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card :=
  _root_.Hypergraph.theoremD H.orig

theorem theoremC (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    306 * H.τ ≤ 51 * H.V.card + 68 * H.E.card - H.n4 :=
  _root_.Hypergraph.theoremC H.orig h4

theorem sharper (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    270 * H.τ + H.n4 ≤ 45 * H.V.card + 60 * H.E.card :=
  _root_.Hypergraph.sharper_unconditional H.orig h4

theorem henningYeo_noTwoBig (H : Hypergraph) (h : H.NoTwoBig) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card :=
  _root_.Hypergraph.henningYeo_noTwoBig H.orig h

theorem henningYeo_fewBig (H : Hypergraph) (h : H.FewBig) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card :=
  _root_.Hypergraph.henningYeo_fewBig H.orig h

theorem twoSeventy_unconditional (H : Hypergraph) :
    270 * H.τ ≤ 48 * H.V.card + 55 * H.E.card :=
  _root_.Hypergraph.twoSeventy_unconditional H.orig

theorem twoFortyThree_unconditional (H : Hypergraph) :
    243 * H.τ ≤ 46 * (H.V.card + H.E.card) :=
  _root_.Hypergraph.twoFortyThree_unconditional H.orig

theorem fourRegular_fortySix (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    135 * H.τ ≤ 46 * H.V.card :=
  _root_.Hypergraph.fourRegular_fortySix H.orig h4

theorem theoremB (H : Hypergraph) (ht : H.NoTriangle) :
    66 * H.τ ≤ 12 * H.V.card + 13 * H.E.card :=
  _root_.Hypergraph.theoremB H.orig ht

theorem theoremC_girth (H : Hypergraph) (hg : H.GirthQ) :
    16 * H.τ ≤ 3 * (H.V.card + H.E.card) :=
  _root_.Hypergraph.theoremC_girth H.orig hg

/-! ## Constants -/

theorem theta35 : sSup ratios3 = 3 / 10 := ratios3_eq ▸ _root_.Hypergraph.theta35

theorem sSup_ratios4_le_fortySix : sSup ratios4 ≤ 46 / 135 :=
  ratios4_eq ▸ _root_.Hypergraph.sSup_ratios4_le_fortySix

theorem c5_lower : 3 / 16 ≤ c5 := c5_eq ▸ _root_.Hypergraph.c5_lower

theorem c5_upper_fortySix : c5 ≤ 46 / 243 := c5_eq ▸ _root_.Hypergraph.c5_upper_fortySix

theorem q5_lower : 12 / 65 ≤ q5 := q5_eq ▸ _root_.Hypergraph.q5_lower

theorem q5_upper : q5 ≤ 46 / 243 := q5_eq ▸ _root_.Hypergraph.q5_upper

theorem q5_le_c5 : q5 ≤ c5 := q5_eq ▸ c5_eq ▸ _root_.Hypergraph.q5_le_c5

theorem q5_gt_of_violator (G : Hypergraph) (hG : G.Connected)
    (h : 3 * (G.V.card + G.E.card) < 16 * G.τ) : 12 / 65 < q5 :=
  q5_eq ▸ _root_.Hypergraph.q5_gt_of_violator G.orig hG h

/-! ## Minimal violators of `16 τ ≤ 3 (n + m)` -/

theorem minimal_violator (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    25 ≤ 5 * (H.E.card : ℤ) - 3 * H.V.card ∧ 25 ≤ (H.V.filter fun v => H.deg v = 4).card ∧
      10 ≤ H.τ :=
  _root_.Hypergraph.minimal_violator H.orig hviol (forall_iff.1 hmin)

theorem section5_connected_critical (H : Hypergraph)
    (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    H.Connected ∧ H.Critical :=
  _root_.Hypergraph.section5_connected_critical H.orig hviol (forall_iff.1 hmin)

theorem section5 (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    H.maxDeg = 4 ∧ 3 * ((H.V.card : ℤ) + H.E.card) - 16 * H.τ = -1 ∧ ∀ v ∈ H.V, H.deg v = 4 →
      (H.delV v).Connected ∧ (H.delV v).Critical ∧
        3 * (((H.delV v).V.card : ℤ) + (H.delV v).E.card) - 16 * (H.delV v).τ = 0 :=
  _root_.Hypergraph.section5 H.orig hviol (forall_iff.1 hmin)

theorem sixteen_of_τ_le_nine (H : Hypergraph) (hτ : H.τ ≤ 9) :
    16 * H.τ ≤ 3 * (H.V.card + H.E.card) :=
  _root_.Hypergraph.sixteen_of_τ_le_nine H.orig hτ

/-! ## Other uniformities -/

theorem sharp_every_odd (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    ∃ H : HypergraphK k, H.V.Nonempty ∧ H.E.card = 6 ∧ H.IsRegular 3 ∧ H.τ = 3 ∧
      2 * k * H.τ = 3 * H.V.card :=
  existsK_iff.2 (_root_.HypergraphK.sharp_every_odd k hk hodd)

theorem conjecture13_attained (k : ℕ) (hk : 2 ≤ k) :
    ∃ H : HypergraphK k, H.V.Nonempty ∧ H.IsRegular 3 ∧ 2 * k * H.τ = 3 * H.V.card :=
  existsK_iff.2 (_root_.HypergraphK.conjecture13_attained k hk)

theorem theta37_ge : (3 : ℝ) / 14 ≤ sSup ratios37 := ratios37_eq ▸ _root_.HypergraphK.theta37_ge

theorem theta37_le_CM : sSup ratios37 ≤ 8 / 35 := ratios37_eq ▸ _root_.HypergraphK.theta37_le_CM

theorem cm7 (H : HypergraphK 7) (h3 : ∀ v ∈ H.V, H.deg v ≤ 3) :
    10 * H.τ ≤ H.V.card + 3 * H.E.card :=
  _root_.HypergraphK.cm7 H.orig h3

/-- Füredi's theorem for 3-uniform multi-hypergraphs: the edges are `t i`, so they may repeat -/
theorem furedi_three (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → Finset (Finset ℕ))
    (ht : ∀ i, (t i).card = 3) (w : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hm : ∀ v, ∑ i ∈ Finset.univ.filter (fun i => v ∈ t i), w i ≤ 1) :
    ∃ M : Finset ι, (M : Set ι).PairwiseDisjoint t ∧ 3 * ∑ i, w i ≤ 7 * (M.card : ℚ) :=
  _root_.furedi_three ι t ht w hw hm

/-! ## The 30-vertex critical hypergraph -/

def Y30lists : List (List ℕ) :=
  [[1,14,19,23,25], [2,15,18,20,26], [3,16,19,21,27], [4,17,20,22,28], [5,12,21,23,29], [0,13,18,22,24], [2,9,12,14,22], [3,10,13,15,23], [4,11,14,16,18], [5,6,15,17,19], [0,7,12,16,20], [1,8,13,17,21], [2,3,7,17,24], [3,4,8,12,25], [4,5,9,13,26], [0,5,10,14,27], [0,1,11,15,28], [1,2,6,16,29], [8,9,19,24,28], [9,10,20,25,29], [10,11,21,24,26], [6,11,22,25,27], [6,7,23,26,28], [7,8,18,27,29]]

def Y30 : Hypergraph where
  V := Finset.range 30
  E := (Y30lists.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

theorem Y30_τ : Y30.τ = 8 := _root_.Hypergraph.Y30_τ
theorem Y30_linear : ∀ e ∈ Y30.E, ∀ f ∈ Y30.E, e ≠ f → (e ∩ f).card ≤ 1 :=
  _root_.Hypergraph.Y30_linear
theorem Y30_critical : Y30.Critical := _root_.Hypergraph.Y30_critical
theorem Y30_delV_τ : ∀ v ∈ Y30.V, (Y30.delV v).τ = 7 := _root_.Hypergraph.Y30_delV_τ
theorem Y30_delV_critical : ∀ v ∈ Y30.V, (Y30.delV v).Critical :=
  _root_.Hypergraph.Y30_delV_critical
theorem Y30_delV_connected : ∀ v ∈ Y30.V, (Y30.delV v).Connected :=
  _root_.Hypergraph.Y30_delV_connected

end Statement
