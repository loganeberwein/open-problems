import CliqueFactors.Sharp
import CliqueFactors.Target6
import CliqueFactors.Target7
import CliqueFactors.Target9
import CliqueFactors.Two.Final

/-!
# The headline statements, with the definitions they depend on

Read this file to see what is claimed. The definitions below are restated here in full; every
theorem is closed by the theorem of the same name in the project, so the file only compiles if the
restated definitions agree with the ones used in the proofs. `SimpleGraph`, `IsNClique`,
`Coloring` and `degree` are Mathlib's.

    lake env lean Statement.lean
-/

namespace Statement

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `G` has a `K_k`-factor: disjoint `k`-cliques covering all vertices -/
def HasCliqueFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Finset (Finset V), (∀ s ∈ P, G.IsNClique k s) ∧
    (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = univ

/-- `F` has an equitable `m`-colouring with all classes of size `k` -/
def HasEquitable (F : SimpleGraph V) (m k : ℕ) : Prop :=
  ∃ C : F.Coloring (Fin m), ∀ i, (univ.filter fun v => C v = i).card = k

/-- the Balogh–Kostochka–Treglown degree condition; `e` lists the vertices by degree and
index `i : Fin (r * m)` is the paper's `d_{i+1}` -/
def BKT (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (e : Fin (r * m) ≃ V) : Prop :=
  (∀ i : Fin (r * m), i.val + 1 < m → (r - 2) * m + (i.val + 1) ≤ G.degree (e i)) ∧
  (∀ i : Fin (r * m), i.val = m → (r - 1) * m ≤ G.degree (e i))

theorem hajnal_szemeredi_complement (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasEquitable Gᶜ m k :=
  CliqueFactors.hajnal_szemeredi_complement G k m hn hdeg

theorem hajnal_szemeredi_cliqueFactor (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasCliqueFactor G k :=
  CliqueFactors.hajnal_szemeredi_cliqueFactor G k m hn hdeg

theorem hajnal_szemeredi_equitable (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hdeg : ∀ v, G.degree v ≤ r) :
    ∃ C : G.Coloring (Fin (r + 1)), ∀ i j,
      (univ.filter fun v => C v = i).card ≤ (univ.filter fun v => C v = j).card + 1 :=
  CliqueFactors.hajnal_szemeredi_equitable G r hdeg

theorem theorem_A (F : SimpleGraph V) [DecidableRel F.Adj] (k m : ℕ) (S : Finset V) (x : V)
    (hn : Fintype.card V = k * m) (hS : S.card + 1 = k)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hx : x ∉ S)
    (hrest : ∃ c : V → ℕ, (∀ v ∉ insert x S, c v < m - 1) ∧
      (∀ u ∉ insert x S, ∀ v ∉ insert x S, F.Adj u v → c u ≠ c v) ∧
      ∀ i < m - 1, (univ.filter fun v => v ∉ insert x S ∧ c v = i).card = k)
    (hdeg : ∀ v ∉ S, F.degree v + 1 ≤ m)
    (hsum : ∑ s ∈ S, F.degree s ≤ k * (m - 1)) :
    HasEquitable F m k :=
  CliqueFactors.theorem_A F k m S x hn hS hSind hx hrest hdeg hsum

theorem theorem_B (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (h0 : ∀ i : Fin (r * m), i.val = 0 → (r - 2) * m + 1 ≤ G.degree (e i))
    (h1 : ∀ i : Fin (r * m), i.val = 1 → (r - 1) * m ≤ G.degree (e i)) :
    HasCliqueFactor G r :=
  CliqueFactors.theorem_B G r m hr hm e hmono h0 h1

/-- parts of sizes `1, 2m−1, m, m` -/
def size (m : ℕ) : Fin 4 → ℕ := ![1, 2 * m - 1, m, m]

/-- the second part is a clique; all pairs of distinct parts are joined except the first two -/
def joined (p q : Fin 4) : Prop := if p = q then p = 1 else p.val + q.val ≠ 1

instance : DecidableRel joined := fun p q => by unfold joined; infer_instance

/-- the extremal graph -/
def sharpGraph (m : ℕ) : SimpleGraph (Σ p : Fin 4, Fin (size m p)) where
  Adj u v := u ≠ v ∧ joined u.1 v.1
  symm := (CliqueFactors.sharpGraph m).symm
  loopless := (CliqueFactors.sharpGraph m).loopless

instance (m : ℕ) : DecidableRel (sharpGraph m).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ joined u.1 v.1))

theorem sharpness (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (Σ p : Fin 4, Fin (size m p)) = 4 * m ∧
      (∃ a, (sharpGraph m).degree a = 2 * m ∧ ∀ v, v ≠ a → 3 * m ≤ (sharpGraph m).degree v) ∧
      ¬ HasCliqueFactor (sharpGraph m) 4 :=
  CliqueFactors.sharpness m hm

theorem m_two (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (4 * 2) ≃ V)
    (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 2 e) : HasCliqueFactor G 4 :=
  CliqueFactors.m_two G e he h

/-- Li–Zhang, `r = 3` -/
theorem liZhang_r3 (W : Type*) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ)
    (e : Fin (3 * m) ≃ W) (he : Monotone fun i => G.degree (e i)) (h : BKT G 3 m e) :
    HasCliqueFactor G 3 :=
  CliqueFactors.liZhang_r3 W G m e he h

theorem theorem_C_unconditional (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (e : Fin (4 * m) ≃ V) (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 m e)
    (T : Finset V) (hT : T.card = m) (indep : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) :
    HasCliqueFactor G 4 :=
  CliqueFactors.theorem_C_unconditional G m e he h T hT indep

/-- two vertices below `(r - 1) m` allowed: all `r ≥ 2`, `m ≥ 1` -/
theorem bkt_two_deficient (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (hm : 1 ≤ m) (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (hbkt : BKT G r m e) (h3 : ∀ i : Fin (r * m), i.val = 2 → (r - 1) * m ≤ G.degree (e i)) :
    HasCliqueFactor G r :=
  CliqueFactors.bkt_two_deficient G r m hr hm e hmono hbkt h3

/-- the Balogh–Kostochka–Treglown conjecture for `m ≤ 3` and every `r ≥ 2` -/
theorem bkt_m_le_three (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (hm : 1 ≤ m) (hm3 : m ≤ 3) (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (hbkt : BKT G r m e) : HasCliqueFactor G r :=
  CliqueFactors.bkt_m_le_three G r m hr hm hm3 e hmono hbkt

end Statement
