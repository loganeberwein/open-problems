import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation

/-!
# Definitions: 5-uniform hypergraphs, transversals, degrees, components, criticality
-/

/-- A 5-uniform hypergraph: a finite vertex set and a finite set of edges, each edge a
5-element subset of the vertex set. -/
structure Hypergraph where
  /-- the vertex set -/
  V : Finset ℕ
  /-- the edge set (a `Finset`, so there are no repeated edges) -/
  E : Finset (Finset ℕ)
  /-- every edge is a subset of the vertex set -/
  subset : ∀ e ∈ E, e ⊆ V
  /-- every edge has exactly five elements -/
  uniform : ∀ e ∈ E, e.card = 5

namespace Hypergraph

/-- `T` is a transversal: a set of vertices meeting every edge. -/
def IsTransversal (H : Hypergraph) (T : Finset ℕ) : Prop :=
  T ⊆ H.V ∧ ∀ e ∈ H.E, (e ∩ T).Nonempty

instance (H : Hypergraph) : DecidablePred H.IsTransversal := fun T => by
  unfold IsTransversal; infer_instance

/-- the finite set of all transversals -/
def transversals (H : Hypergraph) : Finset (Finset ℕ) :=
  H.V.powerset.filter H.IsTransversal

theorem transversals_nonempty (H : Hypergraph) : H.transversals.Nonempty := by
  refine ⟨H.V, ?_⟩
  simp only [transversals, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun e he => ?_⟩
  rw [Finset.inter_eq_left.2 (H.subset e he), ← Finset.card_pos, H.uniform e he]
  decide

/-- the transversal number τ(H) -/
def τ (H : Hypergraph) : ℕ :=
  (H.transversals.image Finset.card).min' (H.transversals_nonempty.image _)

/-- the degree of a vertex -/
def deg (H : Hypergraph) (v : ℕ) : ℕ := (H.E.filter (fun e => v ∈ e)).card

/-- the maximum degree Δ(H) -/
def maxDeg (H : Hypergraph) : ℕ := H.V.sup H.deg

/-- `H − v`: delete the vertex `v` and all edges containing it. -/
def delV (H : Hypergraph) (v : ℕ) : Hypergraph where
  V := H.V.erase v
  E := H.E.filter (fun e => v ∉ e)
  subset e he x hx := by
    rw [Finset.mem_filter] at he
    exact Finset.mem_erase.2 ⟨fun h => he.2 (h ▸ hx), H.subset e he.1 hx⟩
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

/-- `H − e`: delete the edge `e`, keeping every vertex. -/
def delE (H : Hypergraph) (e : Finset ℕ) : Hypergraph where
  V := H.V
  E := H.E.erase e
  subset f hf := H.subset f (Finset.mem_of_mem_erase hf)
  uniform f hf := H.uniform f (Finset.mem_of_mem_erase hf)

/-- `H` is critical: deleting any edge lowers τ. -/
def Critical (H : Hypergraph) : Prop := ∀ e ∈ H.E, (H.delE e).τ < H.τ

/-- two vertices are linked if they lie in a common edge -/
def Linked (H : Hypergraph) (u w : ℕ) : Prop := ∃ e ∈ H.E, u ∈ e ∧ w ∈ e

open Classical in
/-- the component of `v`: its class under the transitive closure of `Linked` -/
noncomputable def compOf (H : Hypergraph) (v : ℕ) : Finset ℕ :=
  H.V.filter (fun w => Relation.ReflTransGen H.Linked v w)

/-- the set of components of `H` (as vertex sets) -/
noncomputable def comps (H : Hypergraph) : Finset (Finset ℕ) := H.V.image H.compOf

/-- `H` is connected if it has exactly one component. -/
def Connected (H : Hypergraph) : Prop := H.comps.card = 1

end Hypergraph
