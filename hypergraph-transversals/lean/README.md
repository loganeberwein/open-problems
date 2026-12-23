# Transversals of 5-uniform hypergraphs, formalized in Lean 4

Lean 4.37.1 with Mathlib v4.37.1.

```
lake build
lake env lean AxiomCheck.lean
```

The saved output of the second command is in `axioms.txt`.

## Status

All targets 1–13 are formalized. No `sorry`, `admit`, new axiom, `unsafe` or `native_decide`
is used anywhere. Finite facts about fixed objects use kernel `decide`, including Target 13.
Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (or a
subset of these).

`τ`, `n` and `m` are `H.τ`, `H.V.card` and `H.E.card`. Inequalities are stated in `ℕ` with the
denominators cleared.

## Where the formalization differs from the written text

- **Components** are defined as classes of the reflexive-transitive closure of "lies in a
  common edge".
- **Lemmas A, B, C** are stated for 5-uniform hypergraphs only, which is all the proofs use.
- **Lemma C** (Stehlík) is stated as `2 τ ≤ m + 1`. It holds without the "at least one edge"
  hypothesis.
- **Theorem 1.** Step 6 of the written proof and the claim `Δ(C') ≤ 3` in the gadget step are
  not needed. No step of the written proof was found to be false.
- **Target 8.** The adapted gadget lemmas are one general lemma (`gadgetΦ`, for `μ = 1, 2, 3`).
  No missing case was found in the case analysis.
- **Target 4, supremum form.** The written argument (apply Theorem 2 to each component) gives
  `1440 τ ≤ 491 n + 5 c`, which does not by itself bound `sup τ/n` by `491/1440`, because
  `5c/n` need not tend to 0. The bound is nevertheless true and is proved by a different
  argument: `fourRegular_sup` in `Target4Sup.lean` (also a consequence of Theorem D).
- **Target 3** uses a maximal set chosen by cardinality instead of the greedy construction.
- **Target 11** does not use Brooks' theorem. A component with a vertex of degree at most 3
  gives the greedy argument one unit of slack; a 4-regular component is handled by
  `exists_indep_sixteen`.
- **Target 13.** The lower bound `τ ≥ 8` comes from a branching search (`hitSearch`) with a
  soundness proof, evaluated by the kernel.
- **Target 6** statements hold for every `k`, including `k = 0`.

## Not done

The optional sanity check (no 5-uniform hypergraph on at most 9 vertices violates Theorem 1,
by `decide`) is not included. There are `2^126` edge sets on 9 vertices, so it cannot be
enumerated directly, and no reduction small enough for `decide` was built.

## Files

| File | Content |
|---|---|
| `Hypergraph5/Defs.lean` | hypergraphs, transversals, `τ`, degrees, components, criticality |
| `Hypergraph5/Basic.lean` | basic facts on `τ`, restriction to components |
| `Hypergraph5/Critical.lean` | Lemmas A, B, C |
| `Hypergraph5/Gadget.lean` | the gadget lemma |
| `Hypergraph5/Main.lean`, `Finish.lean` | proof of Theorem 1 |
| `Hypergraph5/Theorems.lean` | Theorem 1 and Corollaries 1, 2 |
| `Hypergraph5/Small.lean` | helpers for finite examples |
| `Hypergraph5/Target2.lean` … `Target13.lean` | one file per target (`Target4Sup.lean` is the second part of Target 4) |
| `AxiomCheck.lean`, `axioms.txt` | axiom check and its output |

## Definitions

### `Hypergraph5/Defs.lean`

```lean
structure Hypergraph where
  /-- the vertex set -/
  V : Finset ℕ
  /-- the edge set (a `Finset`, so there are no repeated edges) -/
  E : Finset (Finset ℕ)
  /-- every edge is a subset of the vertex set -/
  subset : ∀ e ∈ E, e ⊆ V
  /-- every edge has exactly five elements -/
  uniform : ∀ e ∈ E, e.card = 5

def IsTransversal (H : Hypergraph) (T : Finset ℕ) : Prop :=
  T ⊆ H.V ∧ ∀ e ∈ H.E, (e ∩ T).Nonempty

def transversals (H : Hypergraph) : Finset (Finset ℕ) :=
  H.V.powerset.filter H.IsTransversal

def τ (H : Hypergraph) : ℕ :=
  (H.transversals.image Finset.card).min' (H.transversals_nonempty.image _)

def deg (H : Hypergraph) (v : ℕ) : ℕ := (H.E.filter (fun e => v ∈ e)).card

def maxDeg (H : Hypergraph) : ℕ := H.V.sup H.deg

def delV (H : Hypergraph) (v : ℕ) : Hypergraph where
  V := H.V.erase v
  E := H.E.filter (fun e => v ∉ e)
  subset e he x hx := by
    rw [Finset.mem_filter] at he
    exact Finset.mem_erase.2 ⟨fun h => he.2 (h ▸ hx), H.subset e he.1 hx⟩
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

def delE (H : Hypergraph) (e : Finset ℕ) : Hypergraph where
  V := H.V
  E := H.E.erase e
  subset f hf := H.subset f (Finset.mem_of_mem_erase hf)
  uniform f hf := H.uniform f (Finset.mem_of_mem_erase hf)

def Critical (H : Hypergraph) : Prop := ∀ e ∈ H.E, (H.delE e).τ < H.τ

def Linked (H : Hypergraph) (u w : ℕ) : Prop := ∃ e ∈ H.E, u ∈ e ∧ w ∈ e

noncomputable def compOf (H : Hypergraph) (v : ℕ) : Finset ℕ :=
  H.V.filter (fun w => Relation.ReflTransGen H.Linked v w)

noncomputable def comps (H : Hypergraph) : Finset (Finset ℕ) := H.V.image H.compOf

def Connected (H : Hypergraph) : Prop := H.comps.card = 1
```

### `Hypergraph5/Basic.lean`

```lean
def MinT (H : Hypergraph) (T : Finset ℕ) : Prop := H.IsTransversal T ∧ T.card = H.τ

def restrict (H : Hypergraph) (S : Finset ℕ) : Hypergraph where
  V := S
  E := H.E.filter (fun e => e ⊆ S)
  subset _ he := (Finset.mem_filter.1 he).2
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

def Closed (H : Hypergraph) (S : Finset ℕ) : Prop := ∀ e ∈ H.E, e ⊆ S ∨ Disjoint e S

structure IsPartition (H : Hypergraph) (P : Finset (Finset ℕ)) : Prop where
  disj : (P : Set (Finset ℕ)).PairwiseDisjoint id
  closed : ∀ C ∈ P, H.Closed C
  cover : P.biUnion id = H.V

def Big (H : Hypergraph) (C : Finset ℕ) : Prop := (H.restrict C).E.Nonempty
```

### `Hypergraph5/Critical.lean`

```lean
def keep (H : Hypergraph) (F : Finset (Finset ℕ)) : Hypergraph where
  V := H.V
  E := H.E.filter (fun e => e ∈ F)
  subset e he := H.subset e (Finset.mem_filter.1 he).1
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

def touching (H K : Hypergraph) (U : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (H.E \ K.E).filter (fun f => ∃ C ∈ U, (f ∩ C).Nonempty)

structure Setup (H : Hypergraph) (v : ℕ) (K : Hypergraph) : Prop where
  V_eq : K.V = H.V.erase v
  E_sub : K.E ⊆ (H.delV v).E
  crit : K.Critical
  tau : K.τ + 1 = H.τ
```

### `Hypergraph5/Gadget.lean`

```lean
def Ψ (H : Hypergraph) : ℤ := 3 * H.V.card + 4 * H.E.card - 18 * H.τ
```

### `Hypergraph5/Main.lean`

```lean
structure Ctx (H : Hypergraph) : Prop where
  conn : H.Connected
  crit : H.Critical
  deg_le : ∀ v ∈ H.V, H.deg v ≤ 3
  IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card → 0 ≤ G.Ψ
  neg : H.Ψ < 0

structure Star (H : Hypergraph) (v : ℕ) : Prop where
  tau : (H.delV v).τ + 1 = H.τ
  crit : (H.delV v).Critical
  card : (H.delV v).comps.card = 2
  big : ∀ C ∈ (H.delV v).comps, (H.delV v).Big C
  edges : ∀ C ∈ (H.delV v).comps,
    ((H.delV v).restrict C).E.card + 1 = 2 * ((H.delV v).restrict C).τ
  sum : ∑ C ∈ (H.delV v).comps, ((H.delV v).restrict C).Ψ
    = 3 * H.V.card - 5 * H.E.card - 6

structure Pair (H : Hypergraph) (v : ℕ) (C₁ C₂ : Finset ℕ) : Prop where
  ctx : H.Ctx
  mem : v ∈ H.V
  deg : H.deg v = 3
  ne : C₁ ≠ C₂
  comps : (H.delV v).comps = {C₁, C₂}
```

### `Hypergraph5/Target2.lean`

```lean
def F : Hypergraph where
  V := Finset.range 10
  E := {{2, 3, 4, 6, 9}, {0, 1, 2, 4, 7}, {1, 3, 6, 7, 8}, {0, 4, 5, 6, 8},
        {2, 5, 7, 8, 9}, {0, 1, 3, 5, 9}}
  subset := by decide
  uniform := by decide

def Ftriples : List (List ℕ) :=
  [[2,4,6], [2,3,6], [1,2,5], [1,3,6], [1,2,4], [4,5,6], [1,3,4], [2,3,5], [3,4,5], [1,5,6]]

def ratios3 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 3) ∧
    r = (H.τ : ℝ) / H.V.card}

def G8 : Hypergraph where
  V := Finset.range 8
  E := {{0, 1, 2, 3, 4}, {0, 1, 5, 6, 7}, {2, 3, 5, 6, 7}}
  subset := by decide
  uniform := by decide
```

### `Hypergraph5/Target3.lean`

```lean
def star (H : Hypergraph) (x : ℕ) : Finset ℕ := (H.E.filter (fun e => x ∈ e)).biUnion id

def Indep (H : Hypergraph) (X : Finset ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ e ∈ H.E, x ∈ e → y ∈ e → x = y

def delSet (H : Hypergraph) (X : Finset ℕ) : Hypergraph where
  V := H.V \ X
  E := H.E.filter (fun e => Disjoint e X)
  subset e he x hx := by
    obtain ⟨he, hd⟩ := Finset.mem_filter.1 he
    exact Finset.mem_sdiff.2 ⟨H.subset e he hx, Finset.disjoint_left.1 hd hx⟩
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1
```

### `Hypergraph5/Target6.lean`

```lean
def Hk (k : ℕ) : Hypergraph := link F 0 10 k F_zero_mem F_lt_ten
```

### `Hypergraph5/Target7.lean`

```lean
def shift (M c x : ℕ) : ℕ := M * c + x

def copyV (c : ℕ) : Finset ℕ := G.V.image (shift M c)

def copyE (c : ℕ) : Finset (Finset ℕ) := G.E.image (fun e => e.image (shift M c))

def linkEdge (i : ℕ) : Finset ℕ := (Finset.range 5).image (fun j => shift M (4 * i + j) w)

def link (hw : w ∈ G.V) (hM : ∀ x ∈ G.V, x < M) : Hypergraph where
  V := (Finset.range (4 * k + 1)).biUnion (G.copyV M)
  E := (Finset.range (4 * k + 1)).biUnion (G.copyE M) ∪ (Finset.range k).image (linkEdge w M)
  subset := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.image_subset_image (G.subset f hf)).trans
        (Finset.subset_biUnion_of_mem (G.copyV M) hc)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hi hj
      exact Finset.mem_biUnion.2 ⟨4 * i + j, Finset.mem_range.2 (by omega),
        Finset.mem_image_of_mem _ hw⟩
  uniform := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨c, _, h⟩ := Finset.mem_biUnion.1 h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.card_image_of_injective _ (shift_injective M c), G.uniform f hf]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      exact card_linkEdge hM hw i
```

### `Hypergraph5/Target8.lean`

```lean
def Φ (H : Hypergraph) : ℤ := 3 * (H.V.card + H.E.card) - 16 * H.τ

def Gadgets (C : Finset ℕ) : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → μ ≤ 3 → ∀ S ⊆ E4, S.card ≤ μ → (∀ e ∈ S, μ ≤ (e ∩ C).card) → Meets C S

def Cover3 (E4 : Finset (Finset ℕ)) (Meets : Finset ℕ → Finset (Finset ℕ) → Prop)
    (A B C : Finset ℕ) : Prop :=
  ∃ S₁ S₂ S₃, Meets A S₁ ∧ Meets B S₂ ∧ Meets C S₃ ∧ E4 ⊆ S₁ ∪ S₂ ∪ S₃

def Touches (E4 : Finset (Finset ℕ)) (U : Finset (Finset ℕ)) : Prop :=
  U.card + 1 ≤ (E4.filter (fun e => ∃ C ∈ U, (e ∩ C).Nonempty)).card
```

### `Hypergraph5/Target9.lean`

```lean
def X9 : Hypergraph where
  V := Finset.range 10
  E := {{0,1,2,6,7}, {0,2,4,8,9}, {3,5,6,8,9}, {1,2,3,5,7}, {0,2,4,5,6}, {1,3,4,5,7},
        {4,6,7,8,9}}
  subset := by decide
  uniform := by decide
```

### `Hypergraph5/Target10.lean`

```lean
def n4 (H : Hypergraph) : ℕ := (H.V.filter (fun v => H.deg v = 4)).card
```

### `Hypergraph5/Target12.lean`

```lean
def ratios5 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ r = (H.τ : ℝ) / (H.V.card + H.E.card)}

noncomputable def c5 : ℝ := sSup ratios5
```

### `Hypergraph5/Target13.lean`

```lean
def Y30lists : List (List ℕ) :=
  -- explicit data, see the file

def Y30 : Hypergraph where
  V := Finset.range 30
  E := (Y30lists.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

def Y30near : List (Finset ℕ × List (Finset ℕ)) :=
  -- explicit data, see the file

def Y30cover : List (Finset ℕ) :=
  -- explicit data, see the file

def hitSearch : ℕ → List (List ℕ) → Bool
  | 0, es => es.isEmpty
  | _ + 1, [] => true
  | k + 1, e :: es =>
      decide ((e :: es).length ≤ 4 * (k + 1)) &&
        e.any (fun v => hitSearch k ((e :: es).filter (fun f => !f.contains v)))

def chainOK : Finset ℕ → List (Finset ℕ) → Bool
  | _, [] => true
  | acc, e :: l => decide (e ∩ acc).Nonempty && chainOK (acc ∪ e) l

def Y30chains : List (List (Finset ℕ)) :=
  -- explicit data, see the file

def ChainCert (H : Hypergraph) : List (Finset ℕ) → Prop
  | [] => False
  | f :: l => f ∈ H.E ∧ (∀ e ∈ l, e ∈ H.E) ∧ chainOK f l = true ∧
      ∀ w ∈ H.V, ∃ e ∈ f :: l, w ∈ e
```

### `Hypergraph5/Target4Sup.lean`

```lean
def ratios4 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 4) ∧
    r = (H.τ : ℝ) / H.V.card}
```

# Theorems

## Theorem 1 and corollaries — `Hypergraph5/Theorems.lean`

### `theorem1` — fully proved

```lean
Hypergraph.theorem1 (H : Hypergraph) : 18 * H.τ ≤ 3 * H.V.card + 4 * H.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `corollary1` — fully proved

```lean
Hypergraph.corollary1 (H : Hypergraph) (hΔ : H.maxDeg ≤ 3) : 44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `corollary2` — fully proved

```lean
Hypergraph.corollary2 (H : Hypergraph) (h3 : ∀ v ∈ H.V, H.deg v = 3) : 10 * H.τ ≤ 3 * H.V.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 1: the lemmas — `Hypergraph5/Critical.lean`

### `lemmaA` — fully proved

```lean
Hypergraph.lemmaA {H : Hypergraph} (hc : H.Critical) {e : Finset ℕ} (he : e ∈ H.E) {w : ℕ} (hw : w ∈ e) :
  ∃ T, H.MinT T ∧ w ∈ T
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `lemmaB` — fully proved

```lean
Hypergraph.lemmaB {H : Hypergraph} {v : ℕ} {K : Hypergraph} (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
  {U : Finset (Finset ℕ)} (hU : U ⊆ K.comps) (hbig : ∀ C ∈ U, K.Big C) (hne : U.Nonempty) :
  U.card + 1 ≤ (H.touching K U).card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `lemmaC` — fully proved

```lean
Hypergraph.lemmaC (H : Hypergraph) (hcon : H.Connected) (hc : H.Critical) : 2 * H.τ ≤ H.E.card + 1
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 1: the gadget lemma — `Hypergraph5/Gadget.lean`

### `gadget` — fully proved

```lean
Hypergraph.gadget {G : Hypergraph} (hcrit : G.Critical) (hcov : ∀ w ∈ G.V, ∃ e ∈ G.E, w ∈ e)
  (IH : ∀ (G' : Hypergraph), G'.V.card + G'.E.card ≤ G.V.card + G.E.card + 5 → 0 ≤ G'.Ψ) {μ : ℕ} (hμ2 : 2 ≤ μ)
  (hμ5 : μ ≤ 5) (hΨ : G.Ψ + 5 - 3 * ↑μ < 0) {A B : Finset ℕ} (hA : A ⊆ G.V) (hB : B ⊆ G.V) (hAc : μ ≤ A.card)
  (hBc : μ ≤ B.card) : ∃ T, G.MinT T ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 2 — `Hypergraph5/Target2.lean`

### `F_uniform` — fully proved

```lean
Hypergraph.F_uniform (e : Finset ℕ) : e ∈ F.E → e.card = 5
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_regular` — fully proved

```lean
Hypergraph.F_regular (v : ℕ) : v ∈ F.V → F.deg v = 3
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_τ` — fully proved

```lean
Hypergraph.F_τ : F.τ = 3
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_theorem1_sharp` — fully proved

```lean
Hypergraph.F_theorem1_sharp : 18 * F.τ = 3 * F.V.card + 4 * F.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_corollary2_sharp` — fully proved

```lean
Hypergraph.F_corollary2_sharp : 10 * F.τ = 3 * F.V.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_edges_eq_labelClasses` — fully proved

```lean
Hypergraph.F_edges_eq_labelClasses :
  F.E = Finset.image (fun j => {i ∈ Finset.range 10 | j ∈ Ftriples.getD i []}) (Finset.Icc 1 6)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_card_V` — fully proved

```lean
Hypergraph.F_card_V : F.V.card = 10
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `F_card_E` — fully proved

```lean
Hypergraph.F_card_E : F.E.card = 6
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `isGreatest_ratios3` — fully proved

```lean
Hypergraph.isGreatest_ratios3 : IsGreatest ratios3 (3 / 10)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `theta35` — fully proved

```lean
Hypergraph.theta35 : sSup ratios3 = 3 / 10
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `G8_τ` — fully proved

```lean
Hypergraph.G8_τ : G8.τ = 2
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `G8_theorem1_sharp` — fully proved

```lean
Hypergraph.G8_theorem1_sharp : 18 * G8.τ = 3 * G8.V.card + 4 * G8.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 3 — `Hypergraph5/Target3.lean`

### `theorem2` — fully proved

```lean
Hypergraph.theorem2 (H : Hypergraph) (hcon : H.Connected) : 288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card + 1
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 4 — `Hypergraph5/Target4.lean`

### `fourRegular` — fully proved

```lean
Hypergraph.fourRegular (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) : 35 * H.τ ≤ 12 * H.V.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `fourRegular_strong` — fully proved

```lean
Hypergraph.fourRegular_strong (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) :
  1440 * H.τ ≤ 491 * H.V.card + 5 * H.comps.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `fourRegular_all` — fully proved

```lean
Hypergraph.fourRegular_all (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) : 120 * H.τ ≤ 41 * H.V.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `fourRegular_asymptotic` — fully proved

```lean
Hypergraph.fourRegular_asymptotic (ε : ℝ) (hε : 0 < ε) :
  ∃ N, ∀ (H : Hypergraph), H.Connected → (∀ v ∈ H.V, H.deg v = 4) → N ≤ H.V.card → ↑H.τ / ↑H.V.card ≤ 491 / 1440 + ε
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 4: supremum bound — `Hypergraph5/Target4Sup.lean`

### `fourRegular_sup` — fully proved

```lean
Hypergraph.fourRegular_sup (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) : 1440 * H.τ ≤ 491 * H.V.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `sSup_ratios4_le` — fully proved

```lean
Hypergraph.sSup_ratios4_le : sSup ratios4 ≤ 491 / 1440
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 5 — `Hypergraph5/Target5.lean`

### `theorem3` — fully proved

```lean
Hypergraph.theorem3 (H : Hypergraph) (hcon : H.Connected) : 2592 * H.τ ≤ 491 * (H.V.card + H.E.card) + 9
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 6 — `Hypergraph5/Target6.lean`

### `F_vertex_minT` — fully proved

```lean
Hypergraph.F_vertex_minT (v : ℕ) : v ∈ F.V → ∃ T, F.MinT T ∧ v ∈ T
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_uniform` — fully proved

```lean
Hypergraph.Hk_uniform (k : ℕ) (e : Finset ℕ) : e ∈ (Hk k).E → e.card = 5
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_connected` — fully proved

```lean
Hypergraph.Hk_connected (k : ℕ) : (Hk k).Connected
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_card_V` — fully proved

```lean
Hypergraph.Hk_card_V (k : ℕ) : (Hk k).V.card = 40 * k + 10
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_card_E` — fully proved

```lean
Hypergraph.Hk_card_E (k : ℕ) : (Hk k).E.card = 25 * k + 6
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_τ_ge` — fully proved

```lean
Hypergraph.Hk_τ_ge (k : ℕ) : 12 * k + 3 ≤ (Hk k).τ
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_τ` — fully proved

```lean
Hypergraph.Hk_τ (k : ℕ) : (Hk k).τ = 12 * k + 3
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Hk_identity` — fully proved

```lean
Hypergraph.Hk_identity (k : ℕ) : 65 * (Hk k).τ = 12 * ((Hk k).V.card + (Hk k).E.card) + 3
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `q_lower` — fully proved

```lean
Hypergraph.q_lower (q : ℚ) (hq : q < 12 / 65) (C : ℚ) : ∃ k, q * (↑(Hk k).V.card + ↑(Hk k).E.card) + C < ↑(Hk k).τ
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `q_upper` — fully proved

```lean
Hypergraph.q_upper (H : Hypergraph) (hcon : H.Connected) : ↑H.τ ≤ 491 / 2592 * (↑H.V.card + ↑H.E.card) + 9 / 2592
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `erdos_tuza_q5` — fully proved

```lean
Hypergraph.erdos_tuza_q5 :
  (∀ q < 12 / 65, ∀ (C : ℚ), ∃ H, H.Connected ∧ q * (↑H.V.card + ↑H.E.card) + C < ↑H.τ) ∧
    ∃ C, ∀ (H : Hypergraph), H.Connected → ↑H.τ ≤ 491 / 2592 * (↑H.V.card + ↑H.E.card) + C
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 7 — `Hypergraph5/Target7.lean`

### `link_connected` — fully proved

```lean
Hypergraph.link_connected {G : Hypergraph} {w M k : ℕ} (hw : w ∈ G.V) (hM : ∀ x ∈ G.V, x < M) (hG : G.Connected) :
  (G.link w M k hw hM).Connected
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `le_τ_link` — fully proved

```lean
Hypergraph.le_τ_link {G : Hypergraph} {w M k : ℕ} (hw : w ∈ G.V) (hM : ∀ x ∈ G.V, x < M) :
  (4 * k + 1) * G.τ ≤ (G.link w M k hw hM).τ
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `link_n_add_m` — fully proved

```lean
Hypergraph.link_n_add_m {G : Hypergraph} {w M k : ℕ} (hw : w ∈ G.V) (hM : ∀ x ∈ G.V, x < M) :
  (G.link w M k hw hM).V.card + (G.link w M k hw hM).E.card = (4 * k + 1) * (G.V.card + G.E.card) + k
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `linking_lemma` — fully proved

```lean
Hypergraph.linking_lemma (G : Hypergraph) (hG : G.Connected) (k : ℕ) :
  ∃ L, L.Connected ∧ (4 * k + 1) * G.τ ≤ L.τ ∧ L.V.card + L.E.card = (4 * k + 1) * (G.V.card + G.E.card) + k
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `linking_violates` — fully proved

```lean
Hypergraph.linking_violates {G : Hypergraph} (hG : G.Connected) (h : 3 * (G.V.card + G.E.card) + 1 ≤ 16 * G.τ) (k : ℕ) :
  ∃ L, L.Connected ∧ 12 * (L.V.card + L.E.card) + 3 < 65 * L.τ
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `q_requires_sixteen` — fully proved

```lean
Hypergraph.q_requires_sixteen (h : ∀ (H : Hypergraph), H.Connected → 65 * H.τ ≤ 12 * (H.V.card + H.E.card) + 3)
  (G : Hypergraph) : G.Connected → 16 * G.τ ≤ 3 * (G.V.card + G.E.card)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `linking_asymptotic` — fully proved

```lean
Hypergraph.linking_asymptotic {G : Hypergraph} (hG : G.Connected) (h : 3 * (G.V.card + G.E.card) + 1 ≤ 16 * G.τ)
  (C : ℚ) : ∃ L, L.Connected ∧ 12 / 65 * (↑L.V.card + ↑L.E.card) + C < ↑L.τ
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `q_requires_sixteen_asymptotic` — fully proved

```lean
Hypergraph.q_requires_sixteen_asymptotic
  (h : ∃ C, ∀ (H : Hypergraph), H.Connected → ↑H.τ ≤ 12 / 65 * (↑H.V.card + ↑H.E.card) + C) (G : Hypergraph) :
  G.Connected → 16 * G.τ ≤ 3 * (G.V.card + G.E.card)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 8 — `Hypergraph5/Target8.lean`

### `section5` — fully proved

```lean
Hypergraph.section5 (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
  (hmin : ∀ (G : Hypergraph), 3 * (G.V.card + G.E.card) < 16 * G.τ → H.V.card + H.E.card ≤ G.V.card + G.E.card) :
  H.maxDeg = 4 ∧ H.Φ = -1 ∧ ∀ v ∈ H.V, H.deg v = 4 → (H.delV v).Connected ∧ (H.delV v).Critical ∧ (H.delV v).Φ = 0
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 9 — `Hypergraph5/Target9.lean`

### `X9_τ` — fully proved

```lean
Hypergraph.X9_τ : X9.τ = 3
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_critical` — fully proved

```lean
Hypergraph.X9_critical : X9.Critical
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_maxDeg` — fully proved

```lean
Hypergraph.X9_maxDeg : X9.maxDeg = 4
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_deg_four` — fully proved

```lean
Hypergraph.X9_deg_four : X9.deg 4 = 4
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_delV_connected` — fully proved

```lean
Hypergraph.X9_delV_connected : (X9.delV 4).Connected
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_delV_τ` — fully proved

```lean
Hypergraph.X9_delV_τ : (X9.delV 4).τ = 2
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `X9_delV_critical` — fully proved

```lean
Hypergraph.X9_delV_critical : (X9.delV 4).Critical
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 10 — `Hypergraph5/Target10.lean`

### `theoremC` — fully proved

```lean
Hypergraph.theoremC (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) : 306 * H.τ ≤ 51 * H.V.card + 68 * H.E.card - H.n4
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `theoremC_add` — fully proved

```lean
Hypergraph.theoremC_add (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
  306 * H.τ + H.n4 ≤ 51 * H.V.card + 68 * H.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `corollaryC` — fully proved

```lean
Hypergraph.corollaryC (H : Hypergraph) : 34 * H.τ ≤ 6 * H.V.card + 7 * H.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 11 — `Hypergraph5/Target11.lean`

### `theoremD` — fully proved

```lean
Hypergraph.theoremD (H : Hypergraph) : 288 * H.τ ≤ 51 * H.V.card + 59 * H.E.card
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 12 — `Hypergraph5/Target12.lean`

### `tuza_upper` — fully proved

```lean
Hypergraph.tuza_upper (H : Hypergraph) : 2592 * H.τ ≤ 491 * (H.V.card + H.E.card)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `tuza_lower_block` — fully proved

```lean
Hypergraph.tuza_lower_block : F.τ = 3 ∧ F.V.card + F.E.card = 16
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `c5_lower` — fully proved

```lean
Hypergraph.c5_lower : 3 / 16 ≤ c5
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `c5_upper` — fully proved

```lean
Hypergraph.c5_upper : c5 ≤ 491 / 2592
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

## Target 13 — `Hypergraph5/Target13.lean`

### `Y30_edges` — fully proved

```lean
Hypergraph.Y30_edges :
  Y30.E =
    {{1, 14, 19, 23, 25}, {2, 9, 12, 14, 22}, {2, 3, 7, 17, 24}, {8, 9, 19, 24, 28}}.biUnion fun b =>
      Finset.image (fun k => Finset.image (fun x => 6 * (x / 6) + (x % 6 + k) % 6) b) (Finset.range 6)
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_card_V` — fully proved

```lean
Hypergraph.Y30_card_V : Y30.V.card = 30
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_card_E` — fully proved

```lean
Hypergraph.Y30_card_E : Y30.E.card = 24
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_regular` — fully proved

```lean
Hypergraph.Y30_regular (v : ℕ) : v ∈ Y30.V → Y30.deg v = 4
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_linear` — fully proved

```lean
Hypergraph.Y30_linear (e : Finset ℕ) : e ∈ Y30.E → ∀ f ∈ Y30.E, e ≠ f → (e ∩ f).card ≤ 1
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_τ` — fully proved

```lean
Hypergraph.Y30_τ : Y30.τ = 8
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_critical` — fully proved

```lean
Hypergraph.Y30_critical : Y30.Critical
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_delV_τ` — fully proved

```lean
Hypergraph.Y30_delV_τ (v : ℕ) : v ∈ Y30.V → (Y30.delV v).τ = 7
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_delV_critical` — fully proved

```lean
Hypergraph.Y30_delV_critical (v : ℕ) : v ∈ Y30.V → (Y30.delV v).Critical
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]

### `Y30_delV_connected` — fully proved

```lean
Hypergraph.Y30_delV_connected (v : ℕ) : v ∈ Y30.V → (Y30.delV v).Connected
```

Axioms: depends on axioms: [propext, Classical.choice, Quot.sound]
