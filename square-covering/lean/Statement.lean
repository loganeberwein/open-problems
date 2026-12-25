import SquareCover

/-!
# The headline statements, with the definitions they depend on

Read this file to see what is claimed. The definitions are restated here in full, and each theorem
is closed by the theorem of the same name in the project.

    lake env lean Statement.lean
-/

namespace Statement

/-- the closed square of side `a` with centre `z` and unit axes `(c, s)`, `(-s, c)` -/
def closedSq (a : ℝ) (z : ℝ × ℝ) (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - z.1) * c + (p.2 - z.2) * s| ≤ a / 2 ∧
       |-(p.1 - z.1) * s + (p.2 - z.2) * c| ≤ a / 2}

/-- the axis-parallel square `[0, L]²` -/
def box (L : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 L ×ˢ Set.Icc 0 L

/-- a position of a square: centre and unit direction of one side -/
structure Placement where
  z : ℝ × ℝ
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

/-- `N` closed unit squares cover `A` -/
def Covers (N : ℕ) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ P : Fin N → Placement, A ⊆ ⋃ i, closedSq 1 (P i).z (P i).c (P i).s

theorem covers_iff (N : ℕ) (A : Set (ℝ × ℝ)) : Covers N A ↔ SquareCover.Covers N A :=
  ⟨fun ⟨P, h⟩ => ⟨fun i => ⟨(P i).z, (P i).c, (P i).s, (P i).unit⟩, h⟩,
   fun ⟨P, h⟩ => ⟨fun i => ⟨(P i).z, (P i).c, (P i).s, (P i).unit⟩, h⟩⟩

theorem set_eq (N : ℕ) : {L : ℝ | Covers N (box L)} = {L : ℝ | SquareCover.Covers N (SquareCover.box L)} :=
  Set.ext fun L => covers_iff N (box L)

/-- **`S(k² + 1) = k` for every `k ≥ 3`** -/
theorem square_cover_sq_add_one (k : ℕ) (hk : 3 ≤ k) :
    IsGreatest {L : ℝ | Covers (k * k + 1) (box L)} k :=
  set_eq _ ▸ SquareCover.square_cover_sq_add_one k hk

theorem no_cover_sq_add_one (k : ℕ) (hk : 3 ≤ k) (L : ℝ) (hL : (k : ℝ) < L) :
    ¬ Covers (k * k + 1) (box L) :=
  fun h => SquareCover.no_cover_sq_add_one k hk L hL ((covers_iff _ _).1 h)

theorem S10 : IsGreatest {L : ℝ | Covers 10 (box L)} 3 := set_eq _ ▸ SquareCover.K3.S10
theorem S17 : IsGreatest {L : ℝ | Covers 17 (box L)} 4 := set_eq _ ▸ SquareCover.K4.S17
theorem S26 : IsGreatest {L : ℝ | Covers 26 (box L)} 5 := set_eq _ ▸ SquareCover.K5.S26

/-! ### The measure `μ_k` of the paper -/

/-- the step functions `λ`, `λᶜ`, `w` on the quarters of `[0,1]`, zero from `1` on -/
noncomputable def lam (t : ℝ) : ℝ :=
  (Set.Iio (1/4)).indicator (fun _ => 53/100) t + (Set.Ico (1/4) (1/2)).indicator (fun _ => 45/100) t
    + (Set.Ico (1/2) (3/4)).indicator (fun _ => 28/100) t

noncomputable def lamc (t : ℝ) : ℝ :=
  (Set.Iio (1/4)).indicator (fun _ => 41/100) t + (Set.Ico (1/4) (1/2)).indicator (fun _ => 45/100) t
    + (Set.Ico (1/2) (3/4)).indicator (fun _ => 28/100) t

noncomputable def w (t : ℝ) : ℝ :=
  (Set.Ico (1/4) (1/2)).indicator (fun _ => 1/2) t + (Set.Ico (1/2) (3/4)).indicator (fun _ => 1/2) t
    + (Set.Ico (3/4) 1).indicator (fun _ => 26/100) t

/-- the open square of side `1` with centre `z` and unit axes `(c, s)`, `(-s, c)` -/
def openSq (z : ℝ × ℝ) (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | |(p.1 - z.1) * c + (p.2 - z.2) * s| < 1 / 2 ∧
       |-(p.1 - z.1) * s + (p.2 - z.2) * c| < 1 / 2}

/-- mass that the unit segment `e '' (0,1)` with linear density `d` puts into `Q` -/
noncomputable def seg (d : ℝ → ℝ) (e : ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : ℝ :=
  ∫ t in Set.Ioo (0:ℝ) 1, (e ⁻¹' Q).indicator d t

/-- `μ_k(Q)`: area with density `1 - w(x) - w(k-x) - w(y) - w(k-y)` on `[0,k]²`, plus the inward
unit segments at the integer points of the four sides (density `λᶜ` at the corners, else `λ`) -/
noncomputable def mass (k : ℕ) (Q : Set (ℝ × ℝ)) : ℝ :=
  let d : ℕ → ℝ → ℝ := fun j => if j = 0 ∨ j = k then lamc else lam
  (∫ p in Q ∩ box k, 1 - w p.1 - w (k - p.1) - w p.2 - w (k - p.2))
    + ∑ j ∈ Finset.range (k + 1), seg (d j) (fun t => ((j : ℝ), t)) Q
    + ∑ j ∈ Finset.range (k + 1), seg (d j) (fun t => ((j : ℝ), (k : ℝ) - t)) Q
    + ∑ j ∈ Finset.range (k + 1), seg (d j) (fun t => (t, (j : ℝ))) Q
    + ∑ j ∈ Finset.range (k + 1), seg (d j) (fun t => ((k : ℝ) - t, (j : ℝ))) Q

/-- **`μ_k(Q) ≤ 1` for every open unit square `Q` and every `k ≥ 3`** -/
theorem mass_le_one (k : ℕ) (hk : 3 ≤ k) (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) :
    mass k (openSq z c s) ≤ 1 :=
  SquareCover.Gen.F_le_one k SquareCover.Final.localS SquareCover.Final.localC hk z c s hu

end Statement
