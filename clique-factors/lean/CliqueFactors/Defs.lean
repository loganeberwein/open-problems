import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs

/-!
# Equitable colourings of a graph restricted to a vertex set

Colourings are functions `α → ℕ`; only their values on the vertex set `W` matter.
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {α : Type*}

/-- the colour class `i` of `c` inside `W` -/
noncomputable def cls (W : Finset α) (c : α → ℕ) (i : ℕ) : Finset α := W.filter fun v => c v = i

/-- the degree of `v` into `W` -/
noncomputable def deg (F : SimpleGraph α) (W : Finset α) (v : α) : ℕ := (W.filter (F.Adj v)).card

/-- `c` is a proper colouring of `F` on `W` -/
def Proper (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, F.Adj u v → c u ≠ c v

/-- `c` is an equitable colouring of `F` on `W` with `m` classes, each of size `k` -/
def Equit (F : SimpleGraph α) (W : Finset α) (m k : ℕ) (c : α → ℕ) : Prop :=
  (∀ v ∈ W, c v < m) ∧ Proper F W c ∧ ∀ i < m, (cls W c i).card = k

/-- the Hajnal–Szemerédi statement for `m` colours (with all classes of equal size `k`) -/
def HS (α : Type*) (m : ℕ) : Prop :=
  ∀ (F : SimpleGraph α) (W : Finset α) (k : ℕ), W.card = k * m → (∀ v ∈ W, deg F W v + 1 ≤ m) →
    ∃ c, Equit F W m k c

theorem mem_cls {W : Finset α} {c : α → ℕ} {i : ℕ} {v : α} : v ∈ cls W c i ↔ v ∈ W ∧ c v = i :=
  mem_filter

end CliqueFactors
