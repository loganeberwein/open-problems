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
| 5. Complement reformulation | Proved for every r ≥ 2. |
| 6. Sharpness at every index | Proved: the five-part graphs, K_{m+1,m,m,m−1}, and T ∨ H. |
| 7. Theorem D, small m | **Proved for m = 2 only. m = 3 is not formalized** (below). |
| 8. Theorem C | Proved with the external theorem as the named hypothesis `LiZhang_r3`. |
| 9. Li–Zhang (arXiv:2612.07708) | **Proved.** `liZhang_r3 : LiZhang_r3`, so `theorem_C_unconditional` has no external hypothesis. |

The only results that carry a named external hypothesis are `theorem_C`, `theorem_C_complement` and
`colour_rest` (hypothesis `LiZhang_r3`), and `liZhang_r3` discharges it.

### Target 7 at m = 3

The certified search asked for was not run in Lean. The research computation for this case visits
16,411,769 labelled configurations on 12 vertices, which was judged far too large for kernel `decide`
(not tried). Two parts of m = 3 already follow from the theorems
here: a complement with at most one vertex of degree ≥ 3 (`theorem_B`), and a complement containing a
triangle, that is, G with an independent set of size 3 (`theorem_C_unconditional`). The triangle-free
complements with two or three vertices of degree ≥ 3 are not covered.

### Target 9: how the Lean proof relates to the paper

The paper proves a digraph statement. Only the undirected case is formalized, where several steps
simplify (for example, its Lemma 3.4 is immediate). A tiling is a map from vertices to `Option ι`,
and an exchange is a transposition. Corollary 4.2, Lemma 4.3 and Proposition 4.4 are combined into one
induction on the rank of the uncovered vertex (`LiZhang.chain`).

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

def BKT (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (e : Fin (r * m) ≃ V) : Prop :=
  (∀ i : Fin (r * m), i.val + 1 < m → (r - 2) * m + (i.val + 1) ≤ G.degree (e i)) ∧
  (∀ i : Fin (r * m), i.val = m → (r - 1) * m ≤ G.degree (e i))

def CoBKT (F : SimpleGraph V) [DecidableRel F.Adj] (r m : ℕ) (e : Fin (r * m) ≃ V) : Prop :=
  (∀ i : Fin (r * m), i.val + 1 < m → F.degree (e i) ≤ 2 * m - 1 - (i.val + 1)) ∧
  (∀ i : Fin (r * m), i.val = m → F.degree (e i) + 1 ≤ m)

def Star (F : SimpleGraph V) (W : Finset V) (m : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < m → (W.filter fun v => 2 * m - i ≤ deg F W v).card < i) ∧
  (W.filter fun v => m ≤ deg F W v).card ≤ m

def partGraph : SimpleGraph (Σ q : Fin p, Fin (size q)) where
  Adj u v := u ≠ v ∧ J u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, hJ _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def part (q : Fin p) : Finset (Σ q : Fin p, Fin (size q)) :=
  univ.filter fun v => v.1 = q

def bsize (m k : ℕ) : Fin 5 → ℕ := ![k, 2 * m - 2 * k + 1, m, m, k - 1]

def bjoined (a b : Fin 5) : Prop := if a = b then a = 1 ∨ a = 4 else a.val + b.val ≠ 1

abbrev BV (m k : ℕ) := Σ q : Fin 5, Fin (bsize m k q)

def bGraph (m k : ℕ) : SimpleGraph (BV m k) := partGraph (bsize m k) bjoined bjoined_symm

def msize (m : ℕ) : Fin 4 → ℕ := ![m + 1, m, m, m - 1]

abbrev MV (m : ℕ) := Σ q : Fin 4, Fin (msize m q)

def multiGraph (m : ℕ) : SimpleGraph (MV m) :=
  partGraph (msize m) (fun a b => a ≠ b) fun _ _ h => h.symm

def LiZhang_r3 : Prop :=
  ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ)
    (e : Fin (3 * m) ≃ W), (Monotone fun i => G.degree (e i)) → BKT G 3 m e → HasCliqueFactor G 3

noncomputable def cl (f : V → Option ι) (c : Option ι) : Finset V := univ.filter fun v => f v = c

def IsC (G : SimpleGraph V) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b

def Valid (G : SimpleGraph V) (f : V → Option ι) : Prop :=
  (∀ c, (cl f c).card = 3) ∧ ∀ q, IsC G (cl f (some q))

noncomputable def sw (f : V → Option ι) (x y : V) : V → Option ι := f ∘ Equiv.swap x y

structure Ranked (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) : Prop where
  inj : Function.Injective ρ
  mono : ∀ a b, ρ a < ρ b → deg G univ a ≤ deg G univ b
  below : ∀ x, (univ.filter fun v => ρ v < ρ x).card = ρ x
  lt_card : ∀ x, ρ x < Fintype.card V
  low : ∀ x, ρ x + 1 < m → m + ρ x + 1 ≤ deg G univ x
  high : ∀ x, m ≤ ρ x → 2 * m ≤ deg G univ x
  mid : ∀ x, m ≤ ρ x + 1 → 2 * m ≤ deg G univ x + 1

noncomputable def lowT (G : SimpleGraph V) (m : ℕ) (f : V → Option ι) : Finset ι :=
  univ.filter fun q => ∀ v ∈ cl f (some q), deg G univ v < 2 * m

noncomputable def psi (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (f : V → Option ι) : ℕ :=
  ∑ q ∈ lowT G m f, (cl f (some q)).sup ρ

structure Good (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (t s : ℕ) (f : V → Option ι) : Prop where
  valid : Valid G f
  high : ∀ u ∈ cl f none, 2 * m ≤ deg G univ u
  t : (lowT G m f).card = t
  s : psi G m ρ f = s

noncomputable def edgesU (G : SimpleGraph V) (f : V → Option ι) : ℕ :=
  ∑ u ∈ cl f none, deg G (cl f none) u

def Conclusion (G : SimpleGraph V) (ι : Type*) [Fintype ι] (m : ℕ) (ρ : V → ℕ) (t s : ℕ) : Prop :=
  ∃ f : V → Option ι, Good G m ρ t s f ∧
    ∃ R ∈ lowT G m f, ∃ u ∈ cl f none, ∀ v ∈ cl f (some R), G.Adj u v

noncomputable def nu (G : SimpleGraph V) (f : V → Option ι) : ℕ :=
  ∑ c ∈ (cl f none).filter (fun c => deg G (cl f none) c = 2),
    (univ.filter fun q => deg G (cl f (some q)) c = 0).card

structure State (G : SimpleGraph V) (m : ℕ) (ρ : V → ℕ) (C : ι) (p q : V)
    (f : V → Option ι) (x : V) : Prop where
  valid : Valid G f
  hU : cl f none = {x, p, q}
  xp : x ≠ p
  xq : x ≠ q
  pq : p ≠ q
  low : deg G univ x < 2 * m
  hp : 2 * m ≤ deg G univ p
  hq : 2 * m ≤ deg G univ q
  hi : ∃ h ∈ cl f (some C), 2 * m ≤ deg G univ h
  two : 2 ≤ ((cl f (some C)).filter fun v => ρ v < ρ x).card

structure Seq (G : SimpleGraph V) (m : ℕ) : Prop where
  low : ∀ i, i + 1 < m → (univ.filter fun v => deg G univ v < m + i + 1).card ≤ i
  high : (univ.filter fun v => deg G univ v < 2 * m).card ≤ m
  mid : (univ.filter fun v => deg G univ v + 1 < 2 * m).card ≤ m - 1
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
-- Target5.lean
variable {V : Type*} [Fintype V]
-- Target6.lean
variable {V : Type*} [Fintype V]
variable {p : ℕ} (size : Fin p → ℕ) (J : Fin p → Fin p → Prop) (hJ : ∀ a b, J a b → J b a)
-- Target7.lean
variable {V : Type*} [Fintype V]
-- Target8.lean
variable {V : Type u} [Fintype V]
-- LiZhang/Base.lean
variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V}
variable {f : V → Option ι} {x y : V} {q : ι}
-- LiZhang/Lemmas.lean
variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι}
-- LiZhang/Main.lean
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι}
variable {m : ℕ} {ρ : V → ℕ}
-- LiZhang/L35.lean
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ}
variable {ρ : V → ℕ} {t s : ℕ} {x y : V} {q : ι}
-- LiZhang/Path.lean
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ} {ρ : V → ℕ} {t s : ℕ}
-- LiZhang/Chain.lean
variable {V : Type u} [Fintype V] {ι : Type*} [Fintype ι]
variable {G : SimpleGraph V} {f : V → Option ι} {m : ℕ} {ρ : V → ℕ}
variable {C : ι} {p q x y : V}
-- Target9.lean
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {m : ℕ} {ρ : V → ℕ}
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

## Target 5: complement reformulation

### `bkt_iff_cobkt`

```lean
theorem bkt_iff_cobkt (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) : BKT G r m e ↔ CoBKT Gᶜ r m e
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `cliqueFactor_iff_equitable`

```lean
theorem cliqueFactor_iff_equitable (G : SimpleGraph V) (r m : ℕ) (hr : 1 ≤ r)
    (hn : Fintype.card V = r * m) : HasCliqueFactor G r ↔ HasEquitable Gᶜ m r
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `cobkt_iff_star`

```lean
theorem cobkt_iff_star (F : SimpleGraph V) [DecidableRel F.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) (he : Antitone fun i => F.degree (e i)) :
    CoBKT F r m e ↔ Star F univ m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `bkt_iff_star`

```lean
theorem bkt_iff_star (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) (he : Monotone fun i => G.degree (e i)) :
    BKT G r m e ↔ Star Gᶜ univ m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 6: sharpness at every index

### `sharpness_index`

```lean
theorem sharpness_index (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    Fintype.card (BV m k) = 4 * m ∧ ¬ HasCliqueFactor (bGraph m k) 4 ∧
    (∃ e : Fin (4 * m) ≃ BV m k, Monotone fun i => (bGraph m k).degree (e i)) ∧
    ∀ e : Fin (4 * m) ≃ BV m k, (Monotone fun i => (bGraph m k).degree (e i)) →
      (∀ i : Fin (4 * m), i.val + 1 = k → (bGraph m k).degree (e i) + 1 = 2 * m + k) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m → i.val + 1 ≠ k →
        2 * m + (i.val + 1) ≤ (bGraph m k).degree (e i)) ∧
      (∀ i : Fin (4 * m), i.val = m → 3 * m ≤ (bGraph m k).degree (e i))
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharpness_join`

```lean
theorem sharpness_join (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card V = 4 * m) (T : Finset V) (hT : T.card = m + 1)
    (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) (hjoin : ∀ t ∈ T, ∀ v ∉ T, G.Adj t v)
    (hH : ∀ v ∉ T, ((univ \ T).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ m - 1) :
    ¬ HasCliqueFactor G 4 ∧
    ∀ e : Fin (4 * m) ≃ V, (Monotone fun i => G.degree (e i)) →
      (∀ i : Fin (4 * m), i.val = m → G.degree (e i) + 1 = 3 * m) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m → 2 * m + (i.val + 1) ≤ G.degree (e i))
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `sharpness_multipartite`

```lean
theorem sharpness_multipartite (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (MV m) = 4 * m ∧ ¬ HasCliqueFactor (multiGraph m) 4 ∧
    (∃ e : Fin (4 * m) ≃ MV m, Monotone fun i => (multiGraph m).degree (e i)) ∧
    ∀ e : Fin (4 * m) ≃ MV m, (Monotone fun i => (multiGraph m).degree (e i)) →
      (∀ i : Fin (4 * m), i.val ≤ m → (multiGraph m).degree (e i) + 1 = 3 * m) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m →
        2 * m + (i.val + 1) ≤ (multiGraph m).degree (e i))
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 7: Theorem D at m = 2

### `m_two_complement`

```lean
theorem m_two_complement (F : SimpleGraph V) (hn : Fintype.card V = 8)
    (hstar : Star F univ 2) : HasEquitable F 2 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `m_two`

```lean
theorem m_two (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin (4 * 2) ≃ V)
    (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 2 e) : HasCliqueFactor G 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 8: Theorem C (conditional on `LiZhang_r3`)

### `theorem_C_complement`

```lean
theorem theorem_C_complement (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hn : Fintype.card V = 4 * m) (hstar : Star Gᶜ univ m) (T : Finset V)
    (hT : T.card = m) (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) : HasEquitable Gᶜ m 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `theorem_C`

```lean
theorem theorem_C (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (e : Fin (4 * m) ≃ V) (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 m e)
    (T : Finset V) (hT : T.card = m) (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) :
    HasCliqueFactor G 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

## Target 9: the Li–Zhang theorem, and Theorem C without hypothesis

### `liZhang_r3`

```lean
theorem liZhang_r3.{u} : LiZhang_r3.{u}
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `theorem_C_unconditional`

```lean
theorem theorem_C_unconditional {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (e : Fin (4 * m) ≃ V) (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 m e)
    (T : Finset V) (hT : T.card = m) (indep : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) :
    HasCliqueFactor G 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

### `LiZhang.factor_of_seq`

```lean
theorem factor_of_seq (hV : Fintype.card V = 3 * m) (h : Seq G m) : HasCliqueFactor G 3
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

*Target5.lean*

### `exists_sorted`

```lean
theorem exists_sorted (f : V → ℕ) (n : ℕ) (h : Fintype.card V = n) :
    ∃ e : Fin n ≃ V, Monotone fun i => f (e i)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target5.lean*

### `degree_add_degree_compl`

```lean
theorem degree_add_degree_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Gᶜ.degree v + G.degree v + 1 = Fintype.card V
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target5.lean*

### `antitone_compl`

```lean
theorem antitone_compl (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : Fin n ≃ V)
    (h : Monotone fun i => G.degree (e i)) : Antitone fun i => Gᶜ.degree (e i)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target5.lean*

### `antitone_count`

```lean
theorem antitone_count {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (t : ℕ) (j : Fin n) :
    j.val + 1 ≤ (univ.filter fun i => t ≤ f i).card ↔ t ≤ f j
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `two_level`

```lean
theorem two_level (f : V → ℕ) (L : Finset V) (δ Δ : ℕ) (hδ : δ < Δ) (hL : ∀ v ∈ L, f v = δ)
    (hO : ∀ v ∉ L, Δ ≤ f v) {n : ℕ} (e : Fin n ≃ V) (he : Monotone fun i => f (e i))
    (i : Fin n) : (i.val < L.card → f (e i) = δ) ∧ (L.card ≤ i.val → Δ ≤ f (e i))
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `no_factor_of_indep`

```lean
theorem no_factor_of_indep (G : SimpleGraph V) (m : ℕ) (hn : Fintype.card V = 4 * m)
    (I : Finset V) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (hm : m < I.card) :
    ¬ HasCliqueFactor G 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `partGraph_degree`

```lean
theorem partGraph_degree (v : Σ q : Fin p, Fin (size q)) :
    (partGraph size J hJ).degree v + (if J v.1 v.1 then 1 else 0)
      = ∑ q, if J v.1 q then size q else 0
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `mem_part`

```lean
theorem mem_part {q : Fin p} {v : Σ q : Fin p, Fin (size q)} : v ∈ part size q ↔ v.1 = q
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `card_part`

```lean
theorem card_part (q : Fin p) : (part size q).card = size q
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `bjoined_symm`

```lean
theorem bjoined_symm (a b : Fin 5) : bjoined a b → bjoined b a
```

Axioms: `depends on axioms: [propext]`

*Target6.lean*

### `card_BV`

```lean
theorem card_BV (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) : Fintype.card (BV m k) = 4 * m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `bGraph_degrees`

```lean
theorem bGraph_degrees (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) (v : BV m k) :
    (v.1 = 0 → (bGraph m k).degree v = 2 * m + k - 1) ∧
    (v.1 ≠ 0 → 3 * m ≤ (bGraph m k).degree v)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target6.lean*

### `bGraph_no_factor`

```lean
theorem bGraph_no_factor (m k : ℕ) (hk : 1 ≤ k) : ¬ HasCliqueFactor (bGraph m k) 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target7.lean*

### `equit_of_half`

```lean
theorem equit_of_half (F : SimpleGraph V) (hn : Fintype.card V = 8) (X : Finset V)
    (hX : X.card = 4) (h1 : ∀ a ∈ X, ∀ b ∈ X, ¬ F.Adj a b)
    (h2 : ∀ a ∉ X, ∀ b ∉ X, ¬ F.Adj a b) : HasEquitable F 2 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target8.lean*

### `extend_colouring`

```lean
theorem extend_colouring (F : SimpleGraph V) (m : ℕ) (T : Finset V) (hT : T.card = m)
    (d : V → ℕ) (hd : Equit F (univ \ T) m 3 d) (f : T → ℕ) (hf : Function.Injective f)
    (hfm : ∀ t, f t < m) (hav : ∀ t : T, ∀ x ∈ univ \ T, F.Adj t.1 x → d x ≠ f t) :
    HasEquitable F m 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target8.lean*

### `colour_rest`

```lean
theorem colour_rest (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (W : Finset V) (hW : W.card = 3 * m) (F : SimpleGraph V) (hF : F = Gᶜ)
    (hstar : Star F univ m) : ∃ d, Equit F W m 3 d
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.mem_cl`

```lean
theorem mem_cl {f : V → Option ι} {c : Option ι} {v : V} : v ∈ cl f c ↔ f v = c
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.isC_insert`

```lean
theorem isC_insert {a : V} {S : Finset V} (hS : IsC G S) (h : ∀ b ∈ S, a ≠ b → G.Adj a b) :
    IsC G (insert a S)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.isC_triple`

```lean
theorem isC_triple {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) :
    IsC G {a, b, c}
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.card_triple`

```lean
theorem card_triple {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    ({a, b, c} : Finset V).card = 3
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.factor_of`

```lean
theorem factor_of (g : V → Option ι) (h3 : ∀ c, (cl g c).card = 3) (hc : ∀ c, IsC G (cl g c)) :
    HasCliqueFactor G 3
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.factor_two`

```lean
theorem factor_two {f : V → Option ι} (hf : Valid G f) (q : ι) (T1 T2 : Finset V)
    (h1 : IsC G T1) (h2 : IsC G T2) (c1 : T1.card = 3) (c2 : T2.card = 3)
    (hd : Disjoint T1 T2) (hu : T1 ∪ T2 = cl f none ∪ cl f (some q)) : HasCliqueFactor G 3
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_sum`

```lean
theorem deg_sum (f : V → Option ι) (v : V) :
    deg G univ v = deg G (cl f none) v + ∑ q, deg G (cl f (some q)) v
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_le3`

```lean
theorem deg_le3 {f : V → Option ι} (hf : Valid G f) (c : Option ι) (v : V) :
    deg G (cl f c) v ≤ 3
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.adj_of_deg3`

```lean
theorem adj_of_deg3 {f : V → Option ι} (hf : Valid G f) {c : Option ι} {v : V}
    (h : 3 ≤ deg G (cl f c) v) : ∀ u ∈ cl f c, G.Adj v u
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_pos`

```lean
theorem deg_pos {S : Finset V} {v u : V} (hu : u ∈ S) (h : G.Adj v u) : 0 < deg G S v
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.exists_of_deg`

```lean
theorem exists_of_deg {S : Finset V} {v : V} (h : 0 < deg G S v) : ∃ u ∈ S, G.Adj v u
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_eq_zero`

```lean
theorem deg_eq_zero {S : Finset V} {v : V} : deg G S v = 0 ↔ ∀ u ∈ S, ¬ G.Adj v u
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_full`

```lean
theorem deg_full {S : Finset V} {v : V} (h : ∀ u ∈ S, G.Adj v u) : deg G S v = S.card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.deg_three`

```lean
theorem deg_three {a b c v : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    deg G {a, b, c} v = (if G.Adj v a then 1 else 0) + (if G.Adj v b then 1 else 0)
      + (if G.Adj v c then 1 else 0)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.mem_cl_sw`

```lean
theorem mem_cl_sw {f : V → Option ι} {x y v : V} {c : Option ι} :
    v ∈ cl (sw f x y) c ↔ Equiv.swap x y v ∈ cl f c
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.card_cl_sw`

```lean
theorem card_cl_sw (f : V → Option ι) (x y : V) (c : Option ι) :
    (cl (sw f x y) c).card = (cl f c).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.sw_none`

```lean
theorem sw_none (hx : f x = none) (hy : f y = some q) :
    cl (sw f x y) none = insert y ((cl f none).erase x)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.sw_some`

```lean
theorem sw_some (hx : f x = none) (hy : f y = some q) :
    cl (sw f x y) (some q) = insert x ((cl f (some q)).erase y)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.sw_other`

```lean
theorem sw_other (hx : f x = none) (hy : f y = some q) (q' : ι) (h : q' ≠ q) :
    cl (sw f x y) (some q') = cl f (some q')
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Base.lean*

### `LiZhang.sw_valid`

```lean
theorem sw_valid (hf : Valid G f) (hx : f x = none) (hy : f y = some q)
    (h : ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z) : Valid G (sw f x y)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Lemmas.lean*

### `LiZhang.deg_uncovered_le`

```lean
theorem deg_uncovered_le {a c b : V} (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3)
    (hU : cl f none = {c, a, b}) (hca : G.Adj c a) (hcb : G.Adj c b) :
    deg G (cl f none) a ≤ 1 ∧ deg G (cl f none) b ≤ 1
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Lemmas.lean*

### `LiZhang.lemma31`

```lean
theorem lemma31 (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V}
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (q : ι) (hc : 0 < deg G (cl f (some q)) c) :
    deg G (cl f (some q)) a1 + deg G (cl f (some q)) a2 ≤ 4
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Lemmas.lean*

### `LiZhang.lemma31_sum`

```lean
theorem lemma31_sum (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V}
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (hall : ∀ q, 0 < deg G (cl f (some q)) c) :
    deg G univ a1 + deg G univ a2 ≤ 4 * Fintype.card ι + 2
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Lemmas.lean*

### `LiZhang.lemma32`

```lean
theorem lemma32 (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {c a1 a2 : V} {m : ℕ}
    (hm : Fintype.card ι + 1 = m)
    (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1) (n2 : c ≠ a2) (n3 : a1 ≠ a2)
    (h1 : G.Adj c a1) (h2 : G.Adj c a2) (H1 : 2 * m ≤ deg G univ a1) (H2 : 2 * m ≤ deg G univ a2)
    (Hc : 2 * m ≤ deg G univ c + 1) (R : ι) (hR : deg G (cl f (some R)) c = 0)
    (huni : ∀ q, q ≠ R → 0 < deg G (cl f (some q)) c) :
    ∀ y ∈ cl f (some R), deg G univ y < 2 * m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Main.lean*

### `LiZhang.card_uncovered`

```lean
theorem card_uncovered (hf : Valid G f) : (cl f none).card = 3
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Main.lean*

### `LiZhang.split_three`

```lean
theorem split_three {x : V} {S : Finset V} (h : S.card = 3) (hx : x ∈ S) :
    ∃ p q, x ≠ p ∧ x ≠ q ∧ p ≠ q ∧ S = {x, p, q}
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Main.lean*

### `LiZhang.tile_count`

```lean
theorem tile_count (S : Finset V) (hS : S.card = 3) (x : V) :
    deg G S x + (if deg G S x = 0 then 1 else 0) + (if deg G S x = 3 then 1 else 0)
      = 1 + (S.filter fun y => ∀ z ∈ S, z ≠ y → G.Adj x z).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Main.lean*

### `LiZhang.deg_self_le`

```lean
theorem deg_self_le (S : Finset V) (x : V) (hx : x ∈ S) : deg G S x + 1 ≤ S.card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Main.lean*

### `LiZhang.lemma33`

```lean
theorem lemma33 (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hm2 : 2 ≤ m)
    (hfac : ¬ HasCliqueFactor G 3) (hex : ∃ f : V → Option ι, Valid G f) :
    ∃ f : V → Option ι, Valid G f ∧ ∀ u ∈ cl f none, 2 * m ≤ deg G univ u
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.mem_lowT`

```lean
theorem mem_lowT {f : V → Option ι} {q : ι} :
    q ∈ lowT G m f ↔ ∀ v ∈ cl f (some q), deg G univ v < 2 * m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.Good.swap`

```lean
theorem Good.swap (h : Good G m ρ t s f) (hx : f x = none) (hy : f y = some q)
    (hadj : ∀ z ∈ cl f (some q), z ≠ y → G.Adj x z) (Hy : 2 * m ≤ deg G univ y) :
    Good G m ρ t s (sw f x y)
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.edges_three`

```lean
theorem edges_three {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) : edgesU G f = 2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0)
      + (if G.Adj b c then 1 else 0))
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.sw_U`

```lean
theorem sw_U {a b c : V} {y : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (hy : f y = some q) : cl (sw f a y) none = {b, c, y}
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.ne_of_U`

```lean
theorem ne_of_U {a y : V} {S : Finset V} (hU : cl f none = S) (ha : a ∈ S) (hy : f y = some q) :
    a ≠ y
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.no_triangle`

```lean
theorem no_triangle (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) {a b c : V}
    (hU : cl f none = {a, b, c}) (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) : False
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.no_two`

```lean
theorem no_two (hf : Valid G f) (hfac : ¬ HasCliqueFactor G 3) (q : ι) {a b c d e g : V}
    (hU : cl f none = {a, b, c}) (hq : cl f (some q) = {d, e, g}) (n : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (n' : d ≠ e ∧ d ≠ g ∧ e ≠ g)
    (h1 : G.Adj a b) (h2 : G.Adj a d) (h3 : G.Adj b d) (h4 : G.Adj c e) (h5 : G.Adj c g)
    (h6 : G.Adj e g) : False
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.deg_ge_two`

```lean
theorem deg_ge_two {S : Finset V} {v : V} (hS : S.card = 3) (h : 2 ≤ deg G S v) :
    ∃ y ∈ S, ∀ z ∈ S, z ≠ y → G.Adj v z
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.low_of_max`

```lean
theorem low_of_max {f : V → Option ι} {R : ι}
    (h : ∀ y ∈ cl f (some R), 2 * m ≤ deg G univ y → False) : R ∈ lowT G m f
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.case_indep`

```lean
theorem case_indep (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) (hE : edgesU G f = 0)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f) :
    Conclusion G ι m ρ t s
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/L35.lean*

### `LiZhang.case_edge`

```lean
theorem case_edge (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) (ab : G.Adj a b) (ac : ¬ G.Adj a c) (bc : ¬ G.Adj b c)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f) :
    Conclusion G ι m ρ t s
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Path.lean*

### `LiZhang.nu_path`

```lean
theorem nu_path {a b c : V} (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c)
    (n3 : b ≠ c) (ab : G.Adj a b) (ac : G.Adj a c) (bc : ¬ G.Adj b c) :
    nu G f = (univ.filter fun q => deg G (cl f (some q)) a = 0).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Path.lean*

### `LiZhang.move`

```lean
theorem move (h : Good G m ρ t s f) (hfac : ¬ HasCliqueFactor G 3) {a b c y : V} {q : ι}
    (hU : cl f none = {a, b, c}) (n1 : a ≠ b) (n2 : a ≠ c) (n3 : b ≠ c)
    (ac : G.Adj a c) (hy : y ∈ cl f (some q)) (Hy : 2 * m ≤ deg G univ y) (ay : G.Adj a y)
    (hadj : ∀ z ∈ cl f (some q), z ≠ y → G.Adj b z)
    (hw : ∃ z ∈ cl f (some q), z ≠ y ∧ G.Adj a z)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f)
    (E4 : edgesU G f = 4)
    (hmin : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g = 4 → nu G f ≤ nu G g) :
    nu G f ≤ (univ.filter fun q => deg G (cl f (some q)) a = 0).card
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Path.lean*

### `LiZhang.case_path`

```lean
theorem case_path (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : Good G m ρ t s f) {c a1 a2 : V} (hU : cl f none = {c, a1, a2}) (n1 : c ≠ a1)
    (n2 : c ≠ a2) (n3 : a1 ≠ a2) (h1 : G.Adj c a1) (h2 : G.Adj c a2) (h12 : ¬ G.Adj a1 a2)
    (hmax : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g ≤ edgesU G f)
    (hmin : ∀ g : V → Option ι, Good G m ρ t s g → edgesU G g = 4 → nu G f ≤ nu G g) :
    Conclusion G ι m ρ t s
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Path.lean*

### `LiZhang.lemma35`

```lean
theorem lemma35 (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h0 : Good G m ρ t s f) : Conclusion G ι m ρ t s
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Chain.lean*

### `LiZhang.rank_lt_of_low`

```lean
theorem rank_lt_of_low (hR : Ranked G m ρ) (hx : deg G univ x < 2 * m)
    (hp : 2 * m ≤ deg G univ p) : ρ x < ρ p
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Chain.lean*

### `LiZhang.rank_low`

```lean
theorem rank_low (hR : Ranked G m ρ) (hx : deg G univ x < 2 * m) : ρ x < m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Chain.lean*

### `LiZhang.lemma41`

```lean
theorem lemma41 (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    (h : State G m ρ C p q f x) :
    ∃ Q, Q ≠ C ∧ 1 + ((cl f (some Q)).filter fun v => ρ v < ρ x).card
      < deg G (cl f (some Q)) x
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Chain.lean*

### `LiZhang.State.next`

```lean
theorem State.next {Q : ι} (h : State G m ρ C p q f x) (QC : Q ≠ C) (hy : y ∈ cl f (some Q))
    (hadj : ∀ z ∈ cl f (some Q), z ≠ y → G.Adj x z) (lt : ρ x < ρ y)
    (ly : deg G univ y < 2 * m) : State G m ρ C p q (sw f x y) y
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*LiZhang/Chain.lean*

### `LiZhang.chain`

```lean
theorem chain (hR : Ranked G m ρ) (hm : Fintype.card ι + 1 = m) (hfac : ¬ HasCliqueFactor G 3)
    {t s : ℕ} (min_t : ∀ g : V → Option ι, ∀ s', Good G m ρ (lowT G m g).card s' g →
      t ≤ (lowT G m g).card)
    (max_s : ∀ g : V → Option ι, Good G m ρ t (psi G m ρ g) g → psi G m ρ g ≤ s) :
    ∀ n (f : V → Option ι) (x : V), Fintype.card V - ρ x = n → State G m ρ C p q f x →
      (lowT G m f).card + 1 = t → s ≤ psi G m ρ f + ρ x →
      ∀ Q, Q ≠ C → ∀ y ∈ cl f (some Q), (∀ z ∈ cl f (some Q), z ≠ y → G.Adj x z) → ρ x < ρ y →
        psi G m ρ f + ρ x ≤ s ∧ ∀ z ∈ cl f (some Q), z ≠ y → ρ z < ρ x
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target9.lean*

### `LiZhang.Seq.mono`

```lean
theorem Seq.mono {H : SimpleGraph V} (h : Seq G m) (le : G ≤ H) : Seq H m
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target9.lean*

### `LiZhang.exists_ranked`

```lean
theorem exists_ranked (h : Seq G m) : ∃ ρ : V → ℕ, Ranked G m ρ
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target9.lean*

### `LiZhang.tiling_of_factor`

```lean
theorem tiling_of_factor {H : SimpleGraph V} {ι : Type*} [Fintype ι]
    (hm : Fintype.card ι + 1 = m) (hV : Fintype.card V = 3 * m) {P : Finset (Finset V)}
    (hP : ∀ s ∈ P, H.IsNClique 3 s) (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hu : P.biUnion id = univ) (s0 : Finset V) (hs0 : s0 ∈ P)
    (hG : ∀ s ∈ P, s ≠ s0 → IsC G s) :
    ∃ f : V → Option ι, Valid G f ∧ cl f none = s0
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

*Target9.lean*

### `LiZhang.no_counterexample`

```lean
theorem no_counterexample {ι : Type*} [Fintype ι] (hR : Ranked G m ρ)
    (hm : Fintype.card ι + 1 = m) (hm2 : 2 ≤ m) (hfac : ¬ HasCliqueFactor G 3)
    (hex : ∃ f : V → Option ι, Valid G f) : False
```

Axioms: `depends on axioms: [propext, Classical.choice, Quot.sound]`

