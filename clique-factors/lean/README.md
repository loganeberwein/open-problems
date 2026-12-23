# K_k-factors: Hajnal–Szemerédi, rooted augmentation, and a degree-sequence bound

Lean 4.37.1, Mathlib v4.37.1. No `sorry`, `admit`, new axioms, `unsafe` or `native_decide`.

    lake build
    lake env lean AxiomCheck.lean

## Summary

| Target | Result |
|---|---|
| 1. Hajnal–Szemerédi | Not found in Mathlib v4.37.1 (only a title in `docs/1000.yaml`). Proved here, in max-degree, complement-colouring and clique-factor forms. |
| 2. Theorem A | Proved for classes of any size k (the stated case is k = 4). |
| 3. Theorem B | Proved for every r ≥ 2. |
| 4. Sharpness, r = 4 | **Proved for m ≥ 2. The statement as given is false at m = 1** (below). |

### Target 4 at m = 1

The claim "every other degree is at least 3m" fails at m = 1: the one vertex of B has degree 2
(`sharp_degree_B_one`). There is still no K₄-factor (`sharp_no_factor` holds for all m ≥ 1), but the
graph does not meet d₂ ≥ 3m. No other graph can: on four vertices, d₁ ≥ 2 and d₂ ≥ 3 already force a
K₄-factor (`m_one_factor`). So at m = 1 the bound d₁ ≥ 2m+1 **can** be lowered; it is sharp exactly
from m = 2 on.

## Method

Theorem A (`core`) assumes Hajnal–Szemerédi only for fewer than m colours. Hajnal–Szemerédi for m
colours (`hs_all`) then follows from it by induction on the number of edges, so one strong induction on
m gives both. This follows Kierstead and Kostochka, Combin. Probab. Comput. 17 (2008). The steps of
Theorem A were reconstructed from the outline A1–A7.

## Definitions

In `theorem_B`, the order `e` with monotone degrees is the degree sequence d₁ ≤ … ≤ d_{rm}.
`Fin` indices 0 and 1 are d₁ and d₂. Files use `open scoped Classical`.

```lean
noncomputable def cls (W : Finset α) (c : α → ℕ) (i : ℕ) : Finset α := W.filter fun v => c v = i

noncomputable def deg (F : SimpleGraph α) (W : Finset α) (v : α) : ℕ := (W.filter (F.Adj v)).card

def Proper (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, F.Adj u v → c u ≠ c v

def Equit (F : SimpleGraph α) (W : Finset α) (m k : ℕ) (c : α → ℕ) : Prop :=
  (∀ v ∈ W, c v < m) ∧ Proper F W c ∧ ∀ i < m, (cls W c i).card = k

def HS (α : Type*) (m : ℕ) : Prop :=
  ∀ (F : SimpleGraph α) (W : Finset α) (k : ℕ), W.card = k * m → (∀ v ∈ W, deg F W v + 1 ≤ m) →
    ∃ c, Equit F W m k c

def Movable (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (u : α) (j : ℕ) : Prop :=
  ∀ w ∈ W, c w = j → ¬ F.Adj u w

def Arc (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∃ u ∈ W, c u = i ∧ Movable F W c u j

inductive RA (R : ℕ → ℕ → Prop) (r : ℕ) : Finset ℕ → ℕ → Prop
  | root : RA R r {r} r
  | step {s i j} : R i j → i ∉ s → RA R r s j → RA R r (insert i s) i

def Rooted (F : SimpleGraph α) (W : Finset α) (m k r : ℕ) (S : Finset α) (c : α → ℕ) : Prop :=
  (∀ v ∈ W, c v < m) ∧ Proper F W c ∧ cls W c r = S ∧
    ∃ p, p < m ∧ p ≠ r ∧ (cls W c p).card = k + 1 ∧
      ∀ i < m, i ≠ r → i ≠ p → (cls W c i).card = k

noncomputable def Acc (F : SimpleGraph α) (W : Finset α) (c : α → ℕ) (m r : ℕ) : Finset ℕ :=
  (range m).filter fun i => Relation.ReflTransGen (Arc F W c) i r

def HasCliqueFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Finset (Finset V), (∀ s ∈ P, G.IsNClique k s) ∧
    (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = univ

def HasEquitable (F : SimpleGraph V) (m k : ℕ) : Prop :=
  ∃ C : F.Coloring (Fin m), ∀ i, (univ.filter fun v => C v = i).card = k

def size (m : ℕ) : Fin 4 → ℕ := ![1, 2 * m - 1, m, m]

abbrev SharpV (m : ℕ) := Σ p : Fin 4, Fin (size m p)

def joined (p q : Fin 4) : Prop := if p = q then p = 1 else p.val + q.val ≠ 1

def sharpGraph (m : ℕ) : SimpleGraph (SharpV m) where
  Adj u v := u ≠ v ∧ joined u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, joined_symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
```

Section variables:

```lean
-- Defs.lean
variable {α : Type*}
-- Tools.lean
variable {α : Type*} {F : SimpleGraph α} {W : Finset α} {c : α → ℕ}
-- Core.lean
variable {α : Type*} {F : SimpleGraph α} {W S : Finset α} {c : α → ℕ} {m k : ℕ}
-- Final.lean
variable {V : Type*} [Fintype V]
```

## Target 1: Hajnal–Szemerédi

### `hajnal_szemeredi_equitable`

```lean
theorem hajnal_szemeredi_equitable (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hdeg : ∀ v, G.degree v ≤ r) :
    ∃ C : G.Coloring (Fin (r + 1)), ∀ i j,
      (univ.filter fun v => C v = i).card ≤ (univ.filter fun v => C v = j).card + 1
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `hajnal_szemeredi_complement`

```lean
theorem hajnal_szemeredi_complement (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasEquitable Gᶜ m k
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `hajnal_szemeredi_cliqueFactor`

```lean
theorem hajnal_szemeredi_cliqueFactor (G : SimpleGraph V) [DecidableRel G.Adj] (k m : ℕ)
    (hn : Fintype.card V = k * m) (hdeg : ∀ v, (k - 1) * m ≤ G.degree v) :
    HasCliqueFactor G k
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 2: Theorem A

### `theorem_A`

```lean
theorem theorem_A (F : SimpleGraph V) [DecidableRel F.Adj] (k m : ℕ) (S : Finset V) (x : V)
    (hn : Fintype.card V = k * m) (hS : S.card + 1 = k)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hx : x ∉ S)
    (hrest : ∃ c : V → ℕ, (∀ v ∉ insert x S, c v < m - 1) ∧
      (∀ u ∉ insert x S, ∀ v ∉ insert x S, F.Adj u v → c u ≠ c v) ∧
      ∀ i < m - 1, (univ.filter fun v => v ∉ insert x S ∧ c v = i).card = k)
    (hdeg : ∀ v ∉ S, F.degree v + 1 ≤ m)
    (hsum : ∑ s ∈ S, F.degree s ≤ k * (m - 1)) :
    HasEquitable F m k
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 3: Theorem B

### `theorem_B`

```lean
theorem theorem_B (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r) (hm : 1 ≤ m)
    (e : Fin (r * m) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (h0 : ∀ i : Fin (r * m), i.val = 0 → (r - 2) * m + 1 ≤ G.degree (e i))
    (h1 : ∀ i : Fin (r * m), i.val = 1 → (r - 1) * m ≤ G.degree (e i)) :
    HasCliqueFactor G r
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `theorem_B_aux`

```lean
theorem theorem_B_aux (r m : ℕ) (hr : 2 ≤ r) (F : SimpleGraph V) (v : V)
    (hn : Fintype.card V = r * m) (hv : deg F univ v + 2 ≤ 2 * m)
    (hdeg : ∀ u, u ≠ v → deg F univ u + 1 ≤ m) : ∃ c, Equit F univ m r c
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 4: sharpness at r = 4

### `sharpness`

```lean
theorem sharpness (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (SharpV m) = 4 * m ∧
      (∃ a : SharpV m, (sharpGraph m).degree a = 2 * m ∧
        ∀ v, v ≠ a → 3 * m ≤ (sharpGraph m).degree v) ∧
      ¬ HasCliqueFactor (sharpGraph m) 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharp_degree_A`

```lean
theorem sharp_degree_A (m : ℕ) (v : SharpV m) (hv : v.1 = 0) : (sharpGraph m).degree v = 2 * m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharp_degree_other`

```lean
theorem sharp_degree_other (m : ℕ) (hm : 2 ≤ m) (v : SharpV m) (hv : v.1 ≠ 0) :
    3 * m ≤ (sharpGraph m).degree v
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharp_no_factor`

```lean
theorem sharp_no_factor (m : ℕ) (hm : 1 ≤ m) : ¬ HasCliqueFactor (sharpGraph m) 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `card_sharpV`

```lean
theorem card_sharpV (m : ℕ) (hm : 1 ≤ m) : Fintype.card (SharpV m) = 4 * m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharp_degree_B_one`

```lean
theorem sharp_degree_B_one (v : SharpV 1) (hv : v.1 = 1) : (sharpGraph 1).degree v = 2
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `m_one_factor`

```lean
theorem m_one_factor (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (v0 : Fin 4)
    (h : ∀ v, v ≠ v0 → 3 ≤ G.degree v) : HasCliqueFactor G 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Core and supporting theorems

*Defs.lean*

### `mem_cls`

```lean
theorem mem_cls {W : Finset α} {c : α → ℕ} {i : ℕ} {v : α} : v ∈ cls W c i ↔ v ∈ W ∧ c v = i
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `rtg_mono`

```lean
theorem rtg_mono {β : Type*} {R S : β → β → Prop} (h : ∀ a b, R a b → S a b) {a b : β}
    (p : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b
```

Axioms: `does not depend on any axioms`

*Tools.lean*

### `RA.start_mem`

```lean
theorem RA.start_mem {R : ℕ → ℕ → Prop} {r s i} (h : RA R r s i) : i ∈ s
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `RA.reach`

```lean
theorem RA.reach {R : ℕ → ℕ → Prop} {r s i} (h : RA R r s i) :
    ∀ x ∈ s, Relation.ReflTransGen R x r
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `RA.suffix`

```lean
theorem RA.suffix {R : ℕ → ℕ → Prop} {r s j} (h : RA R r s j) :
    ∀ i ∈ s, ∃ s' ⊆ s, RA R r s' i
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `RA.of_reach`

```lean
theorem RA.of_reach {R : ℕ → ℕ → Prop} {r i} (h : Relation.ReflTransGen R i r) :
    ∃ s, RA R r s i
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `RA.congr`

```lean
theorem RA.congr {R R' : ℕ → ℕ → Prop} {r s i} (h : RA R r s i)
    (hR : ∀ a ∈ s, ∀ b ∈ s, b ≠ i → R a b → R' a b) : RA R' r s i
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `shift`

```lean
theorem shift {m r : ℕ} (hp : Proper F W c) (hm : ∀ v ∈ W, c v < m) {s : Finset ℕ} {i : ℕ}
    (h : RA (Arc F W c) r s i) (hs : ∀ t ∈ s, t < m) :
    ∃ c' : α → ℕ, Proper F W c' ∧ (∀ v ∈ W, c' v < m) ∧
      (∀ t, (cls W c' t).card + (if t = i then 1 else 0)
        = (cls W c t).card + (if t = r then 1 else 0)) ∧
      (∀ v, c v ∉ s → c' v = c v) ∧ (∀ v, c v ∈ s → c' v ∈ s) ∧ (∀ v, c' v = i → c v = i)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `glue`

```lean
theorem glue {m q : ℕ} {J : Finset ℕ} {Y : Finset α} {cA d : α → ℕ} (hY : Y ⊆ W)
    (hJ : J ⊆ range m) (hq : q + J.card = m) (hA : Proper F (W \ Y) cA)
    (hAJ : ∀ v ∈ W \ Y, cA v ∈ J) (hd : Proper F Y d) (hdq : ∀ v ∈ Y, d v < q) :
    ∃ (c' : α → ℕ) (e : ℕ → ℕ), (∀ n < q, e n < m ∧ e n ∉ J) ∧
      (∀ i < m, i ∉ J → ∃ n < q, e n = i) ∧ (∀ v ∈ W, c' v < m) ∧ Proper F W c' ∧
      (∀ v ∈ Y, c' v = e (d v)) ∧ (∀ i ∈ J, cls W c' i = cls (W \ Y) cA i) ∧
      (∀ n < q, cls W c' (e n) = cls Y d n)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `deg_eq_sum`

```lean
theorem deg_eq_sum {m : ℕ} {S : Finset α} (h : ∀ v ∈ S, c v < m) (y : α) :
    deg F S y = ∑ j ∈ range m, ((cls S c j).filter (F.Adj y)).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Tools.lean*

### `sum_nb_comm`

```lean
theorem sum_nb_comm (A B : Finset α) :
    ∑ y ∈ A, (B.filter (F.Adj y)).card = ∑ z ∈ B, (A.filter (F.Adj z)).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Core.lean*

### `core`

```lean
theorem core (m : ℕ) (hs : ∀ q < m, HS α q) (F : SimpleGraph α) (W : Finset α) (k : ℕ)
    (S : Finset α) (x : α) (hW : W.card = k * m) (hSW : S ⊆ W) (hSk : S.card + 1 = k)
    (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ F.Adj a b) (hxW : x ∈ W) (hxS : x ∉ S)
    (hrest : ∃ d, Equit F (W \ insert x S) (m - 1) k d)
    (hdeg : ∀ v ∈ W, v ∉ S → deg F W v + 1 ≤ m)
    (hsum : ∑ s ∈ S, deg F W s ≤ k * (m - 1)) : ∃ c, Equit F W m k c
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Core.lean*

### `hs_all`

```lean
theorem hs_all (α : Type*) (m : ℕ) : HS α m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Final.lean*

### `hasEquitable_of_equit`

```lean
theorem hasEquitable_of_equit {F : SimpleGraph V} {m k : ℕ} {c : V → ℕ}
    (h : Equit F univ m k c) : HasEquitable F m k
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Final.lean*

### `factor_of_hasEquitable`

```lean
theorem factor_of_hasEquitable {G : SimpleGraph V} {m k : ℕ} (h : HasEquitable Gᶜ m k) :
    HasCliqueFactor G k
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Final.lean*

### `deg_univ`

```lean
theorem deg_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : deg G univ v = G.degree v
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Final.lean*

### `deg_compl`

```lean
theorem deg_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg Gᶜ univ v + G.degree v + 1 = Fintype.card V
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Sharp.lean*

### `joined_symm`

```lean
theorem joined_symm (p q : Fin 4) : joined p q → joined q p
```

Axioms: `depends on axioms: [propext]`

*Sharp.lean*

### `degree_formula`

```lean
theorem degree_formula (m : ℕ) (v : SharpV m) :
    (sharpGraph m).degree v + (if v.1 = 1 then 1 else 0)
      = ∑ q, if joined v.1 q then size m q else 0
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

