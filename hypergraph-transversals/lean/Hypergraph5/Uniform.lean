import Hypergraph5.Basic

/-!
# Target 14: `k`-uniform hypergraphs

The same definitions as for `Hypergraph`, with edges of size `k`.  The only difference is that
`τ` takes the minimum over `insert |V| {sizes of transversals}`, so that it is defined for
every `k`.  For `k ≥ 1` the vertex set is a transversal and this is the ordinary minimum.
-/

/-- A `k`-uniform hypergraph. -/
structure HypergraphK (k : ℕ) where
  /-- the vertex set -/
  V : Finset ℕ
  /-- the edge set -/
  E : Finset (Finset ℕ)
  /-- every edge is a subset of the vertex set -/
  subset : ∀ e ∈ E, e ⊆ V
  /-- every edge has exactly `k` elements -/
  uniform : ∀ e ∈ E, e.card = k

namespace HypergraphK

variable {k : ℕ}

/-- `T` is a transversal: a set of vertices meeting every edge. -/
def IsTransversal (H : HypergraphK k) (T : Finset ℕ) : Prop :=
  T ⊆ H.V ∧ ∀ e ∈ H.E, (e ∩ T).Nonempty

instance (H : HypergraphK k) : DecidablePred H.IsTransversal := fun T => by
  unfold IsTransversal; infer_instance

/-- the finite set of all transversals -/
def transversals (H : HypergraphK k) : Finset (Finset ℕ) :=
  H.V.powerset.filter H.IsTransversal

/-- the transversal number τ(H) -/
def τ (H : HypergraphK k) : ℕ :=
  (insert H.V.card (H.transversals.image Finset.card)).min' (Finset.insert_nonempty _ _)

/-- the degree of a vertex -/
def deg (H : HypergraphK k) (v : ℕ) : ℕ := (H.E.filter (fun e => v ∈ e)).card

/-- the maximum degree Δ(H) -/
def maxDeg (H : HypergraphK k) : ℕ := H.V.sup H.deg

/-- every vertex has degree `d` -/
def IsRegular (H : HypergraphK k) (d : ℕ) : Prop := ∀ v ∈ H.V, H.deg v = d

/-- `H − v` -/
def delV (H : HypergraphK k) (v : ℕ) : HypergraphK k where
  V := H.V.erase v
  E := H.E.filter (fun e => v ∉ e)
  subset e he x hx := by
    rw [Finset.mem_filter] at he
    exact Finset.mem_erase.2 ⟨fun h => he.2 (h ▸ hx), H.subset e he.1 hx⟩
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

/-- `H − e` -/
def delE (H : HypergraphK k) (e : Finset ℕ) : HypergraphK k where
  V := H.V
  E := H.E.erase e
  subset f hf := H.subset f (Finset.mem_of_mem_erase hf)
  uniform f hf := H.uniform f (Finset.mem_of_mem_erase hf)

/-- `H` is critical: deleting any edge lowers τ. -/
def Critical (H : HypergraphK k) : Prop := ∀ e ∈ H.E, (H.delE e).τ < H.τ

/-- two vertices are linked if they lie in a common edge -/
def Linked (H : HypergraphK k) (u w : ℕ) : Prop := ∃ e ∈ H.E, u ∈ e ∧ w ∈ e

open Classical in
/-- the component of `v` -/
noncomputable def compOf (H : HypergraphK k) (v : ℕ) : Finset ℕ :=
  H.V.filter (fun w => Relation.ReflTransGen H.Linked v w)

/-- the set of components -/
noncomputable def comps (H : HypergraphK k) : Finset (Finset ℕ) := H.V.image H.compOf

/-- `H` is connected if it has exactly one component. -/
def Connected (H : HypergraphK k) : Prop := H.comps.card = 1

end HypergraphK

/-- a 5-uniform `Hypergraph` seen as a `HypergraphK 5` -/
def Hypergraph.toK (H : Hypergraph) : HypergraphK 5 := ⟨H.V, H.E, H.subset, H.uniform⟩

/-- both definitions of `τ` agree -/
theorem Hypergraph.toK_τ (H : Hypergraph) : H.toK.τ = H.τ := by
  have hmem : ∀ T, T ∈ H.toK.transversals ↔ H.IsTransversal T := fun T => by
    simp only [HypergraphK.transversals, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  apply le_antisymm
  · obtain ⟨T, hT, hc⟩ := H.exists_minT
    exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨T, (hmem T).2 hT, hc⟩))
  · refine Finset.le_min' _ _ _ fun t ht => ?_
    rcases Finset.mem_insert.1 ht with h | h
    · have hV : H.IsTransversal H.V := ⟨Finset.Subset.refl _, fun e he => by
        rw [Finset.inter_eq_left.2 (H.subset e he)]; exact H.edge_nonempty he⟩
      exact h ▸ Hypergraph.τ_le hV
    · obtain ⟨T, hT, hc⟩ := Finset.mem_image.1 h
      exact hc ▸ Hypergraph.τ_le ((hmem T).1 hT)
