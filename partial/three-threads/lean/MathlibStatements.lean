/-
Target statements for Sections 2, 3 and 4 of three-threads.pdf, for Lean 4 + Mathlib.
NOT COMPILED: Mathlib was not available where this file was written. Expect small elaboration fixes.
`Stembridge` targets are in StembridgeStatements.lean, which does compile (core Lean 4.36.0).
The algebra behind Section 3 is proved in ThreeRow, FourRowOne, FourRowTwo, FourRowChain, FourRowSigns,
FourRowWide and FourRowFamilies (core Lean 4.36.0).
Proposed home for Section 4: a file on top of RealRooted/BalancedArrays (Board.claims).
-/
import Mathlib

open Polynomial Finset

noncomputable section

/-! ## Section 2: permutations with long cycles -/
namespace LongCycles

/-- Number of descents of a permutation of `Fin n`. -/
def des {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i : Fin n => ∃ h : i.val + 1 < n, π ⟨i.val + 1, h⟩ < π i).card

/-- Every cycle, fixed points included, has length at least `k`. -/
def LongCycle (k : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ j : ℕ, 0 < j → j < k → (π ^ j) i ≠ i

open Classical in
/-- The descent polynomial `D_{n,k}`. -/
def D (n k : ℕ) : ℝ[X] :=
  ∑ π ∈ (univ : Finset (Equiv.Perm (Fin n))).filter (LongCycle k), X ^ des π

/-- TARGET 2a (Theorem 2.1): separators common to all `k, k'`.
`y 0 < … < y (2(n-3)-1) < 0`; sign changes of `D n k / X` occur exactly across `(y (2i), y (2i+1))`,
those of `D (n+1) k' / X` across `(-∞, y 0)`, `(y (2i+1), y (2i+2))`, `(y (last), 0)`. -/
theorem common_separators (n : ℕ) (hn : 6 ≤ n) :
    ∃ y : Fin (2 * (n - 3)) → ℝ, StrictMono y ∧ (∀ i, y i < 0) ∧
      (∀ k, 3 ≤ k → k ≤ n → ∀ i,
        0 < (-1 : ℝ) ^ (n - 3 - (i.val + 1) / 2) * (D n k).divX.eval (y i)) ∧
      (∀ k', 3 ≤ k' → k' ≤ n + 1 → ∀ i,
        0 < (-1 : ℝ) ^ (n - 2 - (i.val + 2) / 2) * (D (n + 1) k').divX.eval (y i)) := by
  sorry

/-- TARGET 2b: the consecutive statement asked in the catalog, as strict root interleaving. -/
theorem consecutive (n k k' : ℕ) (hn : 6 ≤ n) (hk : 3 ≤ k) (hkn : k ≤ n) (hk' : 3 ≤ k')
    (hkn' : k' ≤ n + 1) :
    ∃ (α : Fin (n - 3) → ℝ) (β : Fin (n - 2) → ℝ), StrictMono α ∧ StrictMono β ∧
      (D n k).divX.roots = univ.val.map α ∧ (D (n + 1) k').divX.roots = univ.val.map β ∧
      ∀ i : Fin (n - 3), β ⟨i, by omega⟩ < α i ∧ α i < β ⟨i + 1, by omega⟩ := by
  sorry

/-- TARGET 2c: the two failures for `n = 5`. -/
theorem fails_five : (D 5 4).divX = C 6 * (1 + X) ^ 2 ∧ (D 6 4).divX.eval (-1) = -8 := by
  sorry

end LongCycles

/-! ## Section 3: natural descents of straight shapes -/
namespace NaturalDescents

/-- `Omega_lambda(m+1)`, for `l : Fin r → ℕ` weakly decreasing: the determinant (5) of the note
(the strict-column order polynomial of the shape). -/
def omega {r : ℕ} (l : Fin r → ℕ) (m : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    if j.val ≤ m + i.val then (Nat.choose (l i + m) (m + i.val - j.val) : ℤ) else 0)

/-- `P` is the natural-descent polynomial: `P = (1-t)^(n+1) * ∑ omega l m t^m`. -/
def IsNumerator (n : ℕ) (w : ℕ → ℤ) (P : ℤ[X]) : Prop :=
  (P : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk w

/-- values `∏ (m + b)` for a multiset of real numbers -/
def fval (b : Multiset ℝ) (m : ℕ) : ℝ := (b.map fun a => (m : ℝ) + a).prod

/-- TARGET 3a (Theorem 3.3, box lemma), for real multisets. Domination of sorted multisets is `List.Forall₂`. -/
theorem box (L n : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (B : Finset (Multiset ℝ)) (c : Multiset ℝ → ℝ)
    (hc : ∀ b ∈ B, 0 ≤ c b)
    (hB : ∀ b ∈ insert b₀ B, b.card = n ∧ (∀ a ∈ b, 1 ≤ a ∧ a ≤ L + 1) ∧ ∀ a : ℕ, 1 ≤ a → a ≤ L → (a : ℝ) ∈ b)
    (hbox : ∀ b ∈ B, List.Forall₂ (fun x y => x ≤ y ∧ y ≤ x + 1) (b₀.sort (· ≤ ·)) (b.sort (· ≤ ·)))
    (W : Multiset ℝ → ℝ[X])
    (hW : ∀ b ∈ B, (W b : PowerSeries ℝ) = (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fval b)) :
    (∑ b ∈ B, C (c b) * W b).Splits := by
  sorry

/-- TARGET 3b (Theorem 3.5): at most three rows. -/
theorem three_rows (l : Fin 3 → ℕ) (hl : Antitone l) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3c (Theorem 3.6): shapes `(l₁, l₂, l₃, 1)`. -/
theorem four_rows_one (l : Fin 4 → ℕ) (hl : Antitone l) (h1 : l 3 = 1) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3d (Theorem 3.7): shapes `(l₁, l₂, l₃, 2)`. -/
theorem four_rows_two (l : Fin 4 → ℕ) (hl : Antitone l) (h2 : l 3 = 2) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3e (Theorem 3.8): at most four rows. The algebra is in FourRowChain, FourRowSigns, FourRowWide and
FourRowFamilies; Lemma 3.9 gives the box condition with a real parameter, so the box lemma is needed for real multisets. -/
theorem four_rows (l : Fin 4 → ℕ) (hl : Antitone l) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3f (Theorem 3.12, cases (a), (b); (c), (d) and the single cells are stated in the same way). The identities and signs
of 179 cells are in five_rows/; what is missing is the box lemma, the box conditions and the covering of all shapes by cells. -/
theorem five_rows_small (l : Fin 5 → ℕ) (hl : Antitone l) (h : l 4 = 1 ∨ l 3 ≤ 3) (P : ℤ[X])
    (hP : IsNumerator (∑ i, l i) (omega l) P) : (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3g (Theorem 3.15): near-rectangles, any number of rows. For k = 5 the identities are in five_rows/NearRectangle5.lean. -/
theorem near_rectangle (K a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) (P Q : ℤ[X])
    (hP : IsNumerator (a + K * b) (omega fun i : Fin (K + 1) => if (i : ℕ) = 0 then a else b) P)
    (hQ : IsNumerator (K * a + b) (omega fun i : Fin (K + 1) => if (i : ℕ) = K then b else a) Q) :
    (P.map (Int.castRingHom ℝ)).Splits ∧ (Q.map (Int.castRingHom ℝ)).Splits := by
  sorry

/-- TARGET 3h (Theorem 3.14): arithmetic progressions, any number of rows. -/
theorem arithmetic_progression (k a δ : ℕ) (ha : 1 ≤ a) (P : ℤ[X])
    (hP : IsNumerator (∑ i : Fin k, (a + δ * (k - 1 - i))) (omega fun i : Fin k => a + δ * (k - 1 - i)) P) :
    (P.map (Int.castRingHom ℝ)).Splits := by
  sorry

end NaturalDescents

/-! ## Section 4: balanced arrays with matroid rows -/
namespace MatroidArrays

variable {d n : ℕ}

/-- Matrices given by their rows: every row independent, every column sum `k`. -/
def arrays (I : Fin n → Finset (Fin d) → Prop) [∀ i, DecidablePred (I i)] (k : ℕ) :
    Finset (Fin n → Finset (Fin d)) :=
  univ.filter fun R => (∀ i, I i (R i)) ∧ ∀ c, (univ.filter fun i => c ∈ R i).card = k

/-- For `0 < d` only `k ≤ n` contribute. -/
def poly (I : Fin n → Finset (Fin d) → Prop) [∀ i, DecidablePred (I i)] : ℝ[X] :=
  ∑ k ∈ range (n + 1), C ((arrays I k).card : ℝ) * X ^ k

/-- Independent sets of a direct sum of parallel extensions of uniform matroids.
`block` sends a column to its summand. On summand `b`: at most `cap b` elements, no loops, and no two
chosen columns are parallel (`cls` equal). Uniform matroids: take `cls` injective. -/
structure Blocks (d : ℕ) where
  block : Fin d → ℕ
  cap : ℕ → ℕ
  loop : Fin d → Bool
  cls : Fin d → ℕ

def Blocks.Indep (M : Blocks d) (S : Finset (Fin d)) : Prop :=
  (∀ b, (S.filter fun c => M.block c = b).card ≤ M.cap b) ∧
  (∀ c ∈ S, M.loop c = false) ∧
  ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → M.block c = M.block c' → M.cls c ≠ M.cls c'

open Classical in
/-- TARGET 4a (Theorem 4.1): real, negative zeros. -/
theorem realRooted (hd : 0 < d) (M : Fin n → Blocks d) :
    (poly fun i => (M i).Indep).Splits ∧ ∀ x ∈ (poly fun i => (M i).Indep).roots, x < 0 := by
  sorry

/-- Number of zeros in `(x, 0]`, with multiplicity. -/
def cnt (f : ℝ[X]) (x : ℝ) : ℕ := by
  classical exact (f.roots.filter fun r => x < r ∧ r ≤ 0).card

open Classical in
/-- TARGET 4b (Theorem 4.1): interleaving when a row is added. -/
theorem interleave (hd : 0 < d) (M : Fin (n + 1) → Blocks d) (x : ℝ) (hx : x < 0)
    (h₁ : (poly fun i : Fin n => (M i.castSucc).Indep).eval x ≠ 0)
    (h₂ : (poly fun i => (M i).Indep).eval x ≠ 0) :
    cnt (poly fun i : Fin n => (M i.castSucc).Indep) x ≤ cnt (poly fun i => (M i).Indep) x ∧
    cnt (poly fun i => (M i).Indep) x ≤ cnt (poly fun i : Fin n => (M i.castSucc).Indep) x + 1 := by
  sorry

/-- TARGET 4c, the averaging step of Section 4.3 (Step 2): over the classes `C`,
`∑_C H_j(K \ C) = (s - j) H_j(K)`. Here `φ S` is the summand for an admissible set `S`,
`cls` has exactly `s` values on `K`, and admissible sets have at most one element in each class. -/
theorem class_average {ι : Type*} [DecidableEq ι] (K : Finset ι) (cls : ι → ℕ) (φ : Finset ι → ℝ) (j : ℕ)
    (hj : j ≤ (K.image cls).card) :
    ∑ a ∈ K.image cls, ∑ S ∈ (K.powersetCard j).filter (fun S =>
        Set.InjOn cls (S : Set ι) ∧ ∀ i ∈ S, cls i ≠ a), φ S
      = (((K.image cls).card - j : ℕ) : ℝ) *
        ∑ S ∈ (K.powersetCard j).filter (fun S => Set.InjOn cls (S : Set ι)), φ S := by
  sorry

/-- TARGET 4d (Proposition 4.4): the Rayleigh inequality for independent sets fails for `S8`. -/
theorem s8_numbers : (7724540 : ℕ) * 3885230 < 456183610 * 73730 := by norm_num

end MatroidArrays
end
