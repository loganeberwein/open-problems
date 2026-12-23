import Hypergraph5.Small
import Hypergraph5.Target2
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target 17: the hypergraphs `J`, `H*`, `A`, `B`, `T` and the `H*` certificate

All finite facts are checked by the kernel (`decide`).  Lower bounds on `τ` use the branching
search `noTr`; upper bounds and criticality use explicit transversals.
-/

namespace Hypergraph.T17

open Hypergraph

/-! ## Checkers -/

/-- `noTr L k = true` certifies that no set of at most `k` vertices meets every list of `L`:
branch over the vertices of the first edge not yet met. -/
def noTr : List (List ℕ) → ℕ → Bool
  | [], _ => false
  | _ :: _, 0 => true
  | e :: L, k + 1 => e.all fun v => noTr ((e :: L).filter fun f => !f.contains v) k

theorem noTr_sound (k : ℕ) : ∀ (L : List (List ℕ)) (S : Finset ℕ), noTr L k = true →
    (∀ e ∈ L, ∃ x ∈ e, x ∈ S) → k < S.card := by
  induction k with
  | zero =>
    intro L S h hS
    cases L with
    | nil => simp [noTr] at h
    | cons e L =>
      obtain ⟨x, _, hx⟩ := hS e List.mem_cons_self
      exact Finset.card_pos.2 ⟨x, hx⟩
  | succ k ih =>
    intro L S h hS
    cases L with
    | nil => simp [noTr] at h
    | cons e L =>
      obtain ⟨v, hve, hvS⟩ := hS e List.mem_cons_self
      rw [noTr, List.all_eq_true] at h
      have h1 := ih _ (S.erase v) (h v hve) fun f hf => by
        rw [List.mem_filter] at hf
        obtain ⟨x, hxf, hxS⟩ := hS f hf.1
        refine ⟨x, hxf, Finset.mem_erase.2 ⟨fun hxv => ?_, hxS⟩⟩
        have h2 := hf.2
        rw [← hxv] at h2
        simp [hxf] at h2
      have := Finset.card_erase_add_one hvS
      omega

/-- lower bound on `τ` from the search on a list of edges of `H` -/
theorem le_τ_of_noTr {H : Hypergraph} {L : List (List ℕ)} {k : ℕ}
    (hL : ∀ e ∈ L, e.toFinset ∈ H.E) (h : noTr L k = true) : k + 1 ≤ H.τ := by
  refine le_τ fun S hS => noTr_sound k L S h fun e he => ?_
  obtain ⟨x, hx⟩ := hS.2 _ (hL e he)
  rw [Finset.mem_inter, List.mem_toFinset] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- `τ = k`, from a transversal `S` of size `k` and the search -/
def TauCert (H : Hypergraph) (L : List (List ℕ)) (k : ℕ) (S : Finset ℕ) : Prop :=
  (∀ e ∈ L, e.toFinset ∈ H.E) ∧ noTr L (k - 1) = true ∧ 0 < k ∧ H.IsTransversal S ∧ S.card = k

instance (H L k S) : Decidable (TauCert H L k S) := by unfold TauCert; infer_instance

theorem TauCert.tau {H L k S} (h : TauCert H L k S) : H.τ = k := by
  obtain ⟨hL, hn, hk, hS, hc⟩ := h
  have h1 := le_τ_of_noTr hL hn
  have h2 := τ_le hS
  omega

/-- add to `U` every edge meeting `U` -/
def grow (H : Hypergraph) (U : Finset ℕ) : Finset ℕ :=
  U ∪ (H.E.filter fun e => (e ∩ U).Nonempty).biUnion id

theorem connected_of_grow {H : Hypergraph} (d : ℕ) (hV : H.V.Nonempty)
    (h : ∀ s ∈ H.V, H.V ⊆ (grow H)^[d] {s}) : H.Connected := by
  refine connected_iff.2 ⟨hV, fun S hS ⟨s, hs⟩ hcl => Finset.Subset.antisymm hS ?_⟩
  have step : ∀ U ⊆ S, grow H U ⊆ S := by
    intro U hU x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact hU hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨he, y, hy⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_inter] at hy
    exact hcl.sub_of_mem he hy.1 (hU hy.2) hxe
  have iter : ∀ n, (grow H)^[n] {s} ⊆ S := by
    intro n
    induction n with
    | zero => simpa using hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  exact (h s (hS hs)).trans (iter d)

/-- connected, critical and `τ = k`; `ws` holds the transversals witnessing criticality -/
def Cert (H : Hypergraph) (L : List (List ℕ)) (k : ℕ) (S : Finset ℕ) (ws : List (Finset ℕ)) :
    Prop :=
  TauCert H L k S ∧ (∀ e ∈ H.E, ∃ W ∈ ws, (H.delE e).IsTransversal W ∧ W.card < k) ∧
    H.V.Nonempty ∧ ∀ s ∈ H.V, H.V ⊆ (grow H)^[5] {s}

instance (H L k S ws) : Decidable (Cert H L k S ws) := by unfold Cert; infer_instance

theorem Cert.spec {H L k S ws} (h : Cert H L k S ws) : H.Connected ∧ H.Critical ∧ H.τ = k := by
  obtain ⟨ht, hw, hV, hg⟩ := h
  refine ⟨connected_of_grow 5 hV hg, fun e he => ?_, ht.tau⟩
  obtain ⟨W, _, hW, hc⟩ := hw e he
  rw [ht.tau]
  exact (τ_le hW).trans_lt hc

/-! ## The hypergraphs -/

/-- the edge list of `J` -/
def JL : List (List ℕ) :=
  [[0, 1, 3, 11, 12],
   [0, 1, 5, 6, 9],
   [0, 2, 6, 7, 11],
   [1, 2, 3, 4, 7],
   [1, 2, 8, 9, 10],
   [2, 5, 9, 11, 12],
   [3, 5, 6, 8, 12],
   [3, 5, 7, 9, 10],
   [4, 6, 8, 10, 11],
   [4, 7, 8, 10, 12]]

/-- `J`: 13 vertices, 10 edges -/
def J : Hypergraph where
  V := Finset.range 13
  E := (JL.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

/-- the edge list of `Hstar` -/
def HstarL : List (List ℕ) :=
  [[0, 1, 2, 3, 4],
   [0, 5, 6, 7, 8],
   [0, 9, 10, 11, 12],
   [0, 13, 14, 15, 16],
   [1, 2, 8, 9, 16],
   [5, 11, 14, 15, 17],
   [3, 4, 6, 9, 15],
   [2, 10, 11, 14, 17],
   [3, 6, 11, 13, 16],
   [1, 6, 9, 12, 14],
   [2, 4, 8, 10, 12],
   [4, 5, 7, 13, 16],
   [3, 5, 7, 13, 15],
   [1, 7, 8, 10, 12]]

/-- `H*`: 18 vertices, 14 edges -/
def Hstar : Hypergraph where
  V := Finset.range 18
  E := (HstarL.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

/-- the edge list of `A` -/
def AL : List (List ℕ) :=
  [[0, 1, 2, 3, 4],
   [0, 1, 2, 5, 7],
   [0, 1, 3, 5, 8],
   [0, 1, 3, 6, 9],
   [2, 4, 5, 6, 9],
   [2, 4, 6, 7, 8],
   [3, 6, 7, 8, 9],
   [4, 5, 7, 8, 9]]

/-- `A`: 10 vertices, 8 edges -/
def A : Hypergraph where
  V := Finset.range 10
  E := (AL.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

/-- the edge list of `B` -/
def BL : List (List ℕ) :=
  [[0, 1, 2, 3, 4],
   [0, 1, 5, 12, 13],
   [0, 1, 6, 8, 11],
   [0, 6, 7, 8, 10],
   [1, 4, 8, 10, 12],
   [2, 3, 5, 12, 13],
   [2, 5, 6, 7, 11],
   [2, 7, 9, 10, 13],
   [3, 4, 5, 9, 13],
   [3, 7, 9, 11, 12],
   [4, 6, 9, 10, 11]]

/-- `B`: 14 vertices, 11 edges -/
def B : Hypergraph where
  V := Finset.range 14
  E := (BL.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

/-- the edge list of `T` -/
def TL : List (List ℕ) :=
  [[0, 2, 4, 6, 7],
   [0, 1, 3, 5, 6],
   [1, 2, 3, 5, 7]]

/-- `T`: 8 vertices, 3 edges -/
def T : Hypergraph where
  V := Finset.range 8
  E := (TL.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

set_option maxRecDepth 20000

/-! ## `J` -/

theorem J_cert : Cert J JL 4 {0, 1, 4, 5}
    [{2, 4, 5}, {2, 3, 4}, {1, 4, 5}, {0, 5, 8}, {0, 4, 5}, {0, 3, 8}, {0, 2, 10}, {0, 2, 8}, {1, 5, 7}, {1, 3, 11}] := by decide +kernel

theorem J_connected_critical : J.Connected ∧ J.Critical ∧ J.τ = 4 := J_cert.spec

theorem J_degrees : J.V.card = 13 ∧ J.E.card = 10 ∧ J.deg 0 = 3 ∧ J.deg 4 = 3 ∧
    ∀ v ∈ J.V, v ≠ 0 → v ≠ 4 → J.deg v = 4 := by decide +kernel

theorem J_pairs : ∀ a ∈ J.V, ∀ b ∈ J.V, J.deg a = 4 → J.deg b = 4 → a ≠ b →
    ∃ e ∈ J.E, a ∈ e ∧ b ∈ e := by decide +kernel

/-- a transversal of size 3 of `J − v` -/
def JvT : ℕ → Finset ℕ
  | 1 => {0, 4, 5}
  | 2 => {0, 3, 4}
  | 3 => {0, 2, 4}
  | 5 => {0, 1, 4}
  | 6 => {0, 2, 7}
  | 7 => {0, 2, 6}
  | 8 => {0, 1, 5}
  | 9 => {0, 1, 8}
  | 10 => {0, 1, 5}
  | 11 => {0, 3, 8}
  | 12 => {0, 1, 10}
  | _ => ∅

/-- transversals witnessing that `J − v` is critical -/
def JvW : ℕ → List (Finset ℕ)
  | 1 => [{4, 5}, {6, 7}, {2, 10}, {2, 8}, {5, 7}, {3, 11}]
  | 2 => [{4, 5}, {3, 4}, {0, 10}, {0, 8}, {5, 12}, {3, 6}]
  | 3 => [{2, 4}, {4, 9}, {6, 12}, {0, 8}, {7, 9}, {1, 11}]
  | 5 => [{2, 4}, {1, 4}, {0, 8}, {0, 4}, {1, 7}, {1, 6}]
  | 6 => [{2, 7}, {9, 12}, {3, 12}, {1, 7}, {1, 12}, {1, 5}]
  | 7 => [{2, 6}, {8, 11}, {5, 11}, {0, 8}, {1, 11}, {1, 5}]
  | 8 => [{2, 5}, {2, 3}, {1, 5}, {0, 5}, {0, 3}, {0, 2}]
  | 9 => [{2, 8}, {1, 8}, {0, 8}, {0, 4}, {2, 12}, {1, 6}]
  | 10 => [{2, 5}, {2, 3}, {1, 5}, {0, 5}, {0, 3}, {0, 2}]
  | 11 => [{3, 8}, {5, 8}, {4, 5}, {1, 7}, {1, 8}, {1, 3}]
  | 12 => [{2, 10}, {1, 10}, {0, 10}, {3, 6}, {1, 6}, {1, 7}]
  | _ => []

theorem Jv_cert : ∀ v ∈ J.V, J.deg v = 4 →
    Cert (J.delV v) (JL.filter fun e => !e.contains v) 3 (JvT v) (JvW v) ∧
      ∀ u ∈ (J.delV v).V, (J.delV v).deg u ≠ 4 := by decide +kernel

/-- for every degree-4 vertex `v`, `J − v` is connected, critical, has `τ = 3` and no vertex of
degree 4 -/
theorem J_delV (v : ℕ) (hv : v ∈ J.V) (hd : J.deg v = 4) :
    (J.delV v).Connected ∧ (J.delV v).Critical ∧ (J.delV v).τ = 3 ∧
      ∀ u ∈ (J.delV v).V, (J.delV v).deg u ≠ 4 := by
  obtain ⟨h, h4⟩ := Jv_cert v hv hd
  obtain ⟨a, b, c⟩ := h.spec
  exact ⟨a, b, c, h4⟩

/-! ## `H*` -/

theorem Hstar_cert : Cert Hstar HstarL 5 {0, 1, 2, 3, 5}
    [{5, 6, 10, 16}, {1, 4, 11, 13}, {2, 3, 7, 14}, {1, 3, 5, 10}, {0, 5, 6, 10}, {0, 2, 6, 7}, {0, 8, 13, 14}, {0, 5, 6, 8}, {0, 5, 9, 10}, {0, 10, 15, 16}, {0, 7, 9, 11}, {0, 3, 8, 14}, {0, 1, 4, 11}, {0, 2, 5, 6}] := by decide +kernel

theorem Hstar_connected_critical : Hstar.Connected ∧ Hstar.Critical ∧ Hstar.τ = 5 :=
  Hstar_cert.spec

theorem Hstar_degrees : Hstar.V.card = 18 ∧ Hstar.E.card = 14 ∧
    (∀ v ∈ Finset.range 17, Hstar.deg v = 4) ∧ Hstar.deg 17 = 2 := by decide +kernel

theorem Hstar0_cert : Cert (Hstar.delV 0) (HstarL.filter fun e => !e.contains 0) 4 {1, 2, 3, 5}
    [{5, 6, 10}, {2, 6, 7}, {8, 13, 14}, {5, 6, 8}, {5, 9, 10}, {10, 15, 16}, {7, 9, 11}, {3, 8, 14}, {1, 4, 11}, {2, 5, 6}] := by decide +kernel

theorem Hstar_delV_zero :
    (Hstar.delV 0).Connected ∧ (Hstar.delV 0).Critical ∧ (Hstar.delV 0).τ = 4 := Hstar0_cert.spec

/-! ## `A`, `B`, `T` -/

theorem A_τ : A.τ = 3 := TauCert.tau (L := AL) (S := {0, 2, 7}) (by decide +kernel)

theorem A_regular : ∀ v ∈ A.V, A.deg v = 4 := by decide +kernel

theorem B_τ : B.τ = 4 := TauCert.tau (L := BL) (S := {0, 1, 2, 9}) (by decide +kernel)

theorem T_τ : T.τ = 2 := TauCert.tau (L := TL) (S := {0, 1}) (by decide +kernel)

/-! ## The certificate -/

/-- The weight of `H`: `f d` for every vertex of degree `d`, plus `g s` for every edge containing
exactly `s` vertices of degree 4. -/
def weight (H : Hypergraph) (f g : ℕ → ℝ) : ℝ :=
  ∑ v ∈ H.V, f (H.deg v) + ∑ e ∈ H.E, g (e.filter fun v => H.deg v = 4).card

theorem weight_eq (H : Hypergraph) (f g : ℕ → ℝ) (a b : Multiset ℕ) (ha : H.V.val.map H.deg = a)
    (hb : H.E.val.map (fun e => (e.filter fun v => H.deg v = 4).card) = b) :
    weight H f g = (a.map f).sum + (b.map g).sum := by
  subst ha hb
  rw [Multiset.map_map, Multiset.map_map]
  rfl

theorem weight_Hstar (f g : ℕ → ℝ) : weight Hstar f g = 17 * f 4 + f 2 + 12 * g 5 + 2 * g 4 := by
  rw [weight_eq Hstar f g (Multiset.replicate 17 4 + {2})
    (Multiset.replicate 12 5 + Multiset.replicate 2 4) (by decide +kernel) (by decide +kernel)]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem weight_Hstar0 (f g : ℕ → ℝ) : weight (Hstar.delV 0) f g = 16 * f 3 + f 2 + 10 * g 0 := by
  rw [weight_eq (Hstar.delV 0) f g (Multiset.replicate 16 3 + {2}) (Multiset.replicate 10 0)
    (by decide +kernel) (by decide +kernel)]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat]

theorem weight_F (f g : ℕ → ℝ) : weight F f g = 10 * f 3 + 6 * g 0 := by
  rw [weight_eq F f g (Multiset.replicate 10 3) (Multiset.replicate 6 0)
    (by decide +kernel) (by decide +kernel)]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat]

theorem weight_A (f g : ℕ → ℝ) : weight A f g = 10 * f 4 + 8 * g 5 := by
  rw [weight_eq A f g (Multiset.replicate 10 4) (Multiset.replicate 8 5)
    (by decide +kernel) (by decide +kernel)]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat]

theorem weight_B (f g : ℕ → ℝ) : weight B f g = 13 * f 4 + f 3 + 3 * g 4 + 8 * g 5 := by
  rw [weight_eq B f g (Multiset.replicate 13 4 + {3})
    (Multiset.replicate 3 4 + Multiset.replicate 8 5) (by decide +kernel) (by decide +kernel)]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_replicate, Multiset.sum_singleton, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- **The `H*` certificate.**  Here `f d` weighs a vertex of degree `d` and `g s` an edge with
`s` vertices of degree 4.  The inequalities encode, in order:

1. `17 f₄ − 16 f₃ + 12 g₅ + 2 g₄ − 10 g₀ ≥ 44` is `w(H*) − w(H* − 0) ≥ 44` (deleting vertex 0
   lowers `τ` from 5 to 4);
2. `10 f₃ + 6 g₀ ≥ 132` is `w(F) ≥ 44 τ(F) = 132`, for the hypergraph `F` of Target 2;
3. `10 f₄ + 8 g₅ ≤ 146` is `w(A) ≤ 9 n(A) + 7 m(A) = 146`;
4. `13 f₄ + f₃ + 3 g₄ + 8 g₅ ≤ 203` is `w(B) ≤ 9 n(B) + 7 m(B) = 203`.

They cannot all hold: the multipliers 6, 10, 5, 4 give `0 ≥ 42`.  (`f₀ f₁ f₂ g₁ g₂ g₃` do not
occur.) -/
theorem certificate (f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ g₄ g₅ : ℝ) :
    ¬ (44 ≤ 17 * f₄ - 16 * f₃ + 12 * g₅ + 2 * g₄ - 10 * g₀ ∧
      132 ≤ 10 * f₃ + 6 * g₀ ∧
      10 * f₄ + 8 * g₅ ≤ 146 ∧
      13 * f₄ + f₃ + 3 * g₄ + 8 * g₅ ≤ 203) := by
  rintro ⟨h1, h2, h3, h4⟩
  linarith

/-- The same certificate stated on the hypergraphs: no weights `f`, `g` satisfy the step
inequality for `H*`, the lower bound for `F` and the upper bounds for `A` and `B`. -/
theorem no_weight (f g : ℕ → ℝ) :
    ¬ (44 * ((Hstar.τ : ℝ) - (Hstar.delV 0).τ) ≤ weight Hstar f g - weight (Hstar.delV 0) f g ∧
      44 * (F.τ : ℝ) ≤ weight F f g ∧
      weight A f g ≤ 9 * A.V.card + 7 * A.E.card ∧
      weight B f g ≤ 9 * B.V.card + 7 * B.E.card) := by
  have hA : A.V.card = 10 ∧ A.E.card = 8 := by decide +kernel
  have hB : B.V.card = 14 ∧ B.E.card = 11 := by decide +kernel
  rw [Hstar_connected_critical.2.2, Hstar_delV_zero.2.2, F_τ, weight_Hstar, weight_Hstar0,
    weight_F, weight_A, weight_B, hA.1, hA.2, hB.1, hB.2]
  rintro ⟨h1, h2, h3, h4⟩
  norm_num at h1 h2 h3 h4
  exact certificate (f 0) (f 1) (f 2) (f 3) (f 4) (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    ⟨by linarith, by linarith, by linarith, by linarith⟩

end Hypergraph.T17
