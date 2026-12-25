import Hypergraph5.Indep4
import Hypergraph5.Furedi

/-!
# Theorems with an unproved hypothesis

Nothing in this file is imported by the main build, and nothing in it is a published result.
Each theorem assumes `NoTwelve` (defined in `Indep4.lean`), `HY_Thm9` (below) or
`HY_Thm9_consequence` (defined in `Target21.lean`). Build it with
`lake build Hypergraph5.Conditional`.
-/

namespace Hypergraph

open Finset

variable (H : Hypergraph)

/-- in a minimal counterexample no set is reducible, so `Q` has no 12 pairwise adjacent vertices -/
theorem clique_le_eleven (h12 : NoTwelve) (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4)
    (hred : ∀ S ⊆ H.V, S.Nonempty →
      15 * (S.card + (H.lost S).card) + 17 * (H.hit S).card < 84 * S.card)
    (P : Finset ℕ) (hP : P ⊆ H.Q) (hadj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y) :
    P.card ≤ 11 := by
  by_contra hc
  obtain ⟨C, hCP, hC⟩ := exists_subset_card_eq (show 12 ≤ P.card by omega)
  have hCQ : C ⊆ H.Q := hCP.trans hP
  have hCV : C ⊆ H.V := hCQ.trans (filter_subset _ _)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Finset ℕ)
  set A : ℕ → Finset ℕ := fun x => (H.E.filter fun e => x ∈ e).image f with hA
  have hmemA : ∀ x e, e ∈ H.E → (f e ∈ A x ↔ x ∈ e) := by
    intro x e he
    simp only [hA, mem_image, mem_filter]
    constructor
    · rintro ⟨e', ⟨_, hx⟩, h⟩
      exact hf h ▸ hx
    · exact fun hx => ⟨e, ⟨he, hx⟩, rfl⟩
  have hAcard : ∀ x ∈ C, (A x).card = 4 := by
    intro x hx
    rw [hA]
    simp only
    rw [card_image_of_injective _ hf]
    have h1 := hΔ x (hCV hx)
    have h2 := (mem_filter.1 (hCQ hx)).2
    unfold deg at h1 h2
    omega
  -- no twins
  have hinj : Set.InjOn A C := by
    intro x hx y hy hxy
    by_contra hne
    have hyl : y ∈ H.lost {x} := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨hCV hy, by simpa using Ne.symm hne⟩, fun e he hye => ?_⟩
      have : x ∈ e := (hmemA x e he).1 (hxy ▸ (hmemA y e he).2 hye)
      exact ⟨x, mem_inter.2 ⟨this, mem_singleton_self _⟩⟩
    have hhit : H.hit {x} = H.E.filter fun e => x ∈ e := by
      refine filter_congr fun e _ => ?_
      simp [Finset.Nonempty]
    have h := hred {x} (by simpa using hCV hx) (singleton_nonempty _)
    have h1 := card_pos.2 ⟨y, hyl⟩
    have h4 : (H.hit {x}).card = 4 := by
      rw [hhit, ← card_image_of_injective _ hf]
      exact hAcard x hx
    rw [card_singleton, h4] at h
    omega
  set F := C.image A with hF
  have hFc : F.card = 12 := by rw [hF, card_image_of_injOn hinj, hC]
  have hF4 : ∀ B ∈ F, B.card = 4 := by
    intro B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    exact hAcard x hx
  have hFi : ∀ B ∈ F, ∀ B' ∈ F, (B ∩ B').Nonempty := by
    intro B hB B' hB'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hB'
    by_cases hxy : x = y
    · rw [hxy, inter_self, ← card_pos, hAcard y hy]; omega
    obtain ⟨e, he, hxe, hye⟩ := hadj x (hCP hx) y (hCP hy) hxy
    exact ⟨f e, mem_inter.2 ⟨(hmemA x e he).2 hxe, (hmemA y e he).2 hye⟩⟩
  have hFd : ∀ p, (F.filter fun B => p ∈ B).card ≤ 5 := by
    intro p
    by_cases hp : ∃ e ∈ H.E, f e = p
    · obtain ⟨e, he, rfl⟩ := hp
      have hsub : (F.filter fun B => f e ∈ B) ⊆ e.image A := by
        intro B hB
        obtain ⟨hBF, hp⟩ := mem_filter.1 hB
        obtain ⟨x, _, rfl⟩ := mem_image.1 hBF
        exact mem_image_of_mem _ ((hmemA x e he).1 hp)
      exact (card_le_card hsub).trans (card_image_le.trans (H.uniform e he).le)
    · have : (F.filter fun B => p ∈ B) = ∅ := by
        refine filter_eq_empty_iff.2 fun B hB hpB => hp ?_
        obtain ⟨x, _, rfl⟩ := mem_image.1 hB
        obtain ⟨e, he, h⟩ := mem_image.1 hpB
        exact ⟨e, (mem_filter.1 he).1, h⟩
      simp [this]
  obtain ⟨S', hS', hne, h4, hbad⟩ := h12 F hFc hF4 hFi hFd
  set S := C.filter fun x => A x ∈ S' with hS
  have himg : S.image A = S' := by
    ext B
    simp only [hS, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, h⟩, rfl⟩; exact h
    · intro hB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS' hB)
      exact ⟨x, ⟨hx, hB⟩, rfl⟩
  have hSC : S ⊆ C := filter_subset _ _
  have hScard : S.card = S'.card := by
    rw [← himg, card_image_of_injOn (hinj.mono (by exact_mod_cast hSC))]
  have hU : S'.biUnion id = (H.hit S).image f := by
    ext p
    simp only [← himg, mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨B, ⟨x, hx, rfl⟩, hp⟩
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      rw [mem_filter] at he
      exact ⟨e, mem_filter.2 ⟨he.1, x, mem_inter.2 ⟨he.2, hx⟩⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, x, hx⟩ := mem_filter.1 he
      rw [mem_inter] at hx
      exact ⟨A x, ⟨x, hx.2, rfl⟩, (hmemA x e he).2 hx.1⟩
  have hin : (F.filter fun B => B ⊆ S'.biUnion id).card ≤ S.card + (H.lost S).card := by
    have hsub : (F.filter fun B => B ⊆ S'.biUnion id) ⊆ (S ∪ H.lost S).image A := by
      intro B hB
      obtain ⟨hBF, hsub⟩ := mem_filter.1 hB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hBF
      refine mem_image_of_mem _ (mem_union.2 ?_)
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      refine Or.inr (mem_filter.2 ⟨mem_sdiff.2 ⟨hCV hx, hxS⟩, fun e he hxe => ?_⟩)
      have := hsub ((hmemA x e he).2 hxe)
      rw [hU, mem_image] at this
      obtain ⟨e', he', h⟩ := this
      exact hf h ▸ (mem_filter.1 he').2
    exact (card_le_card hsub).trans (card_image_le.trans (card_union_le _ _))
  have hSne : S.Nonempty := by
    rw [← card_pos, hScard]; exact card_pos.2 hne
  have h := hred S (hSC.trans hCV) hSne
  rw [hU] at hbad hin
  rw [card_image_of_injective _ hf] at hbad
  omega

/-- **Theorem A**, from the finite statement `NoTwelve` -/
theorem theoremA (h12 : NoTwelve) (H : Hypergraph) :
    84 * H.τ ≤ 15 * H.V.card + 17 * H.E.card := by
  induction hn : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_contra hbad
    have hred : ∀ S ⊆ H.V, S.Nonempty →
        15 * (S.card + (H.lost S).card) + 17 * (H.hit S).card < 84 * S.card := by
      intro S hS hne
      by_contra h
      have h1 := H.cut_card_V hS
      have h2 := H.cut_card_E S
      have h3 := H.τ_le_cut hS
      have := card_pos.2 hne
      have h4 := ih _ (show (H.cut S).V.card + (H.cut S).E.card < n by omega) (H.cut S) rfl
      omega
    have hΔ : ∀ v ∈ H.V, H.deg v ≤ 4 := by
      intro v hv
      by_contra h
      have hhit : H.hit {v} = H.E.filter fun e => v ∈ e :=
        filter_congr fun e _ => by simp [Finset.Nonempty]
      have := hred {v} (by simpa using hv) (singleton_nonempty _)
      rw [card_singleton, hhit] at this
      unfold deg at h
      omega
    obtain ⟨X, hXQ, hind, hX⟩ := H.exists_indep_Q hΔ 11 (by omega)
      (H.clique_le_eleven h12 hΔ hred)
    have h1 := H.criterion hΔ hXQ hind
    have h2 := H.five_E_le hΔ
    omega

/-! ## Corollaries -/

/-- `τ ≤ 143 (n + m) / 756` -/
theorem fiveUniform_143 (h12 : NoTwelve) (H : Hypergraph) :
    756 * H.τ ≤ 143 * (H.V.card + H.E.card) := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    by_cases hΔ : ∀ v ∈ H.V, H.deg v ≤ 4
    · have h1 := theoremA h12 H
      have h2 : ∑ v ∈ H.V, H.deg v ≤ ∑ _v ∈ H.V, 4 := sum_le_sum hΔ
      rw [sum_deg, sum_const, smul_eq_mul] at h2
      omega
    · push Not at hΔ
      obtain ⟨v, hv, hd⟩ := hΔ
      have hlt : (H.delV v).V.card < H.V.card := card_erase_lt_of_mem hv
      have h1 := ih _ hlt (H.delV v) rfl
      have h2 := H.τ_le_delV hv
      have h3 := H.delV_card_E v
      have h4 : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
      omega

/-- 4-regular: `τ ≤ 143 n / 420` -/
theorem fourRegular_143 (h12 : NoTwelve) (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    420 * H.τ ≤ 143 * H.V.card := by
  have h1 := theoremA h12 H
  have h2 : ∑ v ∈ H.V, H.deg v = ∑ _v ∈ H.V, 4 := sum_congr rfl h4
  rw [sum_deg, sum_const, smul_eq_mul] at h2
  omega

end Hypergraph

namespace HypergraphK

open Finset

/-- **Target 21** -/
theorem theta37_bound (hHY : HY_Thm9_consequence) (hF : Furedi) (H : HypergraphK 7)
    (hreg : H.IsRegular 3) : 294 * H.τ ≤ 67 * H.V.card := by
  have hm : 3 * H.V.card = 7 * H.E.card := by
    have h1 : ∑ v ∈ H.V, H.deg v = ∑ e ∈ H.E, e.card := by
      unfold deg
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
        (s := H.V) (t := H.E)).trans (sum_congr rfl fun e he => ?_)
      rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.2 (H.subset e he)]
    rw [sum_congr rfl hreg, sum_congr rfl H.uniform, sum_const, sum_const] at h1
    simp only [smul_eq_mul] at h1
    omega
  obtain ⟨M, hM, hbig⟩ := hF H.V (fun v => H.E.filter fun e => (v : ℕ) ∈ e)
    (fun v => hreg v v.2) (fun _ => 1 / 7) (fun _ => by norm_num) (fun e => by
      rw [sum_const, nsmul_eq_mul]
      have h : (univ.filter fun i : H.V => e ∈ H.E.filter fun f => (i : ℕ) ∈ f).card ≤ 7 := by
        by_cases he : e ∈ H.E
        · refine le_trans ?_ (H.uniform e he).le
          refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
            Subtype.val_injective.injOn
          exact (mem_filter.1 (mem_filter.1 hi).2).2
        · rw [filter_eq_empty_iff.2 fun i _ h => he (mem_filter.1 h).1]
          simp
      have : ((univ.filter fun i : H.V => e ∈ H.E.filter fun f => (i : ℕ) ∈ f).card : ℚ) ≤ 7 := by
        exact_mod_cast h
      linarith)
  set X := M.image Subtype.val with hX
  have hXc : X.card = M.card := card_image_of_injective _ Subtype.val_injective
  have hXV : X ⊆ H.V := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx; exact a.2
  have h49 : 3 * H.V.card ≤ 49 * X.card := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hbig
    have : (3 : ℚ) * H.V.card ≤ 49 * M.card := by linarith
    rw [hXc]; exact_mod_cast this
  have hone : ∀ e ∈ H.E, (e ∩ X).card ≤ 1 := by
    intro e he
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨hae, haX⟩ := mem_inter.1 ha
    obtain ⟨hbe, hbX⟩ := mem_inter.1 hb
    obtain ⟨a', ha', rfl⟩ := mem_image.1 haX
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hbX
    by_contra h
    exact disjoint_left.1 (hM ha' hb' fun hab => h (hab ▸ rfl)) (mem_filter.2 ⟨he, hae⟩)
      (mem_filter.2 ⟨he, hbe⟩)
  have hshrink : ∀ e ∈ H.E, ∃ f ⊆ e, f.card = 6 ∧ Disjoint f X := by
    intro e he
    have h7 := H.uniform e he
    by_cases h : (e ∩ X).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxe, hxX⟩ := mem_inter.1 hx
      refine ⟨e.erase x, erase_subset _ _, by rw [card_erase_of_mem hxe, h7], ?_⟩
      refine disjoint_left.2 fun y hy hyX => (mem_erase.1 hy).1 ?_
      exact card_le_one.1 (hone e he) y (mem_inter.2 ⟨(mem_erase.1 hy).2, hyX⟩) x hx
    · obtain ⟨x, hxe⟩ := card_pos.1 (show 0 < e.card by omega)
      refine ⟨e.erase x, erase_subset _ _, by rw [card_erase_of_mem hxe, h7], ?_⟩
      exact disjoint_left.2 fun y hy hyX => h ⟨y, mem_inter.2 ⟨(mem_erase.1 hy).2, hyX⟩⟩
  choose! f hfe hf6 hfX using hshrink
  let H' : HypergraphK 6 :=
    { V := H.V \ X
      E := H.E.image f
      subset := fun g hg x hx => by
        obtain ⟨e, he, rfl⟩ := mem_image.1 hg
        exact mem_sdiff.2 ⟨H.subset e he (hfe e he hx), disjoint_left.1 (hfX e he) hx⟩
      uniform := fun g hg => by
        obtain ⟨e, he, rfl⟩ := mem_image.1 hg
        exact hf6 e he }
  have hΔ : H'.maxDeg ≤ 3 := by
    refine Finset.sup_le fun v hv => ?_
    have h1 : H'.E.filter (fun g => v ∈ g) ⊆ (H.E.filter fun e => v ∈ e).image f := by
      intro g hg
      obtain ⟨hg, hvg⟩ := mem_filter.1 hg
      obtain ⟨e, he, rfl⟩ := mem_image.1 hg
      exact mem_image_of_mem _ (mem_filter.2 ⟨he, hfe e he hvg⟩)
    exact ((card_le_card h1).trans card_image_le).trans (hreg v (mem_sdiff.1 hv).1).le
  have h1 := hHY H' hΔ
  have h2 : H'.V.card + X.card = H.V.card := card_sdiff_add_card_eq_card hXV
  have h3 : H'.E.card ≤ H.E.card := card_image_le
  have h4 : H.τ ≤ H'.τ := by
    obtain ⟨T, hT, hc⟩ := H'.exists_minT
    refine hc ▸ τ_le ⟨hT.1.trans sdiff_subset, fun e he => ?_⟩
    exact (hT.2 (f e) (mem_image_of_mem _ he)).mono (inter_subset_inter_right (hfe e he))
  omega

/-- `θ₃,₇ ≤ 67/294` (conditional) -/
theorem theta37_le (hHY : HY_Thm9_consequence) (hF : Furedi) : sSup ratios37 ≤ 67 / 294 := by
  obtain ⟨H, hV, hreg, _⟩ := sharp37
  refine csSup_le ⟨_, H, card_pos.1 (by omega), hreg, rfl⟩ fun r ⟨G, hG, hGr, hr⟩ => ?_
  have h := theta37_bound hHY hF G hGr
  rw [hr, div_le_div_iff₀ (by exact_mod_cast card_pos.2 hG) (by norm_num)]
  have : ((294 * G.τ : ℕ) : ℝ) ≤ ((67 * G.V.card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- `θ₃,₇ ≤ 67/294`, conditional only on the Henning–Yeo 6-uniform bound. -/
theorem theta37_le_of_HY (hHY : HY_Thm9_consequence) : sSup ratios37 ≤ 67 / 294 :=
  theta37_le hHY furedi_three

end HypergraphK

/-!
# `6 τ ≤ n + m` from Theorem 9 of the Tuza–Vestergaard paper

Henning and Yeo (SIAM J. Discrete Math. 37 (2023) 1275–1310, Theorem 9; restated as Theorem 9 of
European J. Combin. 130 (2025) 104201): a 6-uniform hypergraph with `Δ ≤ 3` satisfies
`20 τ ≤ 2 n + 6 m + Φ(H)`, where `Φ(H)` is the maximum of `2 |B| + |B₁| + ∑_{C ∈ S} f_H(C)` over
vertex-disjoint families of subhypergraphs. `HY_Thm9` below is that statement, keeping from the
family of bad hypergraphs only the property `n = 2 m + 4` (their Lemma 7(a)). It is the only
unproved hypothesis here.
-/

namespace HypergraphK

open Finset

/-- the number of edges of `H` inside `W` -/
def inside (H : HypergraphK 6) (W : Finset ℕ) : ℕ := (H.E.filter fun e => e ⊆ W).card

/-- `W` spans a component of `H` which has `n = 2 m + 4` -/
def IsBadComp (H : HypergraphK 6) (W : Finset ℕ) : Prop :=
  W ⊆ H.V ∧ (∀ e ∈ H.E, (e ∩ W).Nonempty → e ⊆ W) ∧ W.card = 2 * H.inside W + 4

/-- `W` spans a subhypergraph with `n = 2 m + 4`, met by exactly one further edge, in one vertex -/
def IsBadPendant (H : HypergraphK 6) (W : Finset ℕ) : Prop :=
  W ⊆ H.V ∧ (∃ f ∈ H.E, ¬ f ⊆ W ∧ (f ∩ W).card = 1 ∧
      ∀ e ∈ H.E, (e ∩ W).Nonempty → e ⊆ W ∨ e = f) ∧
    W.card = 2 * H.inside W + 4

/-- the table `f_H(C)` as a function of the number `r` of vertices of `C` of degree 2 in `H` -/
def fSB : ℕ → ℕ
  | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 4 | _ => 0

/-- **Henning–Yeo, Theorem 9** (hypothesis). `B`, `P`, `S` are the vertex sets of the bad
components, of the pendant bad subhypergraphs and of the copies of `SB`. -/
def HY_Thm9 : Prop :=
  ∀ H : HypergraphK 6, H.maxDeg ≤ 3 → ∃ B P S : Finset (Finset ℕ),
    (∀ W ∈ B, H.IsBadComp W) ∧ (∀ W ∈ P, H.IsBadPendant W) ∧
    (∀ W ∈ S, W ⊆ H.V ∧ W.card = 9) ∧
    Disjoint B P ∧ Disjoint (B ∪ P) S ∧ ((B ∪ P ∪ S : Finset _) : Set (Finset ℕ)).PairwiseDisjoint id ∧
    20 * H.τ ≤ 2 * H.V.card + 6 * H.E.card + 2 * B.card + P.card +
      ∑ W ∈ S, fSB (W.filter fun v => H.deg v = 2).card

theorem sum_deg_on (H : HypergraphK 6) (W : Finset ℕ) :
    ∑ v ∈ W, H.deg v = ∑ e ∈ H.E, (e ∩ W).card := by
  unfold deg
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
    (s := W) (t := H.E)).trans (sum_congr rfl fun e _ => ?_)
  rw [bipartiteBelow, filter_mem_eq_inter, inter_comm]

theorem sum_inter_inside (H : HypergraphK 6) (W : Finset ℕ) :
    ∑ e ∈ H.E.filter (fun e => e ⊆ W), (e ∩ W).card = 6 * H.inside W := by
  rw [inside, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  rw [mem_filter] at he
  rw [inter_eq_left.2 he.2, H.uniform e he.1]

/-- the deficiency `∑ (3 − d(v))` of a vertex set -/
def defic (H : HypergraphK 6) (W : Finset ℕ) : ℕ := ∑ v ∈ W, (3 - H.deg v)

theorem defic_add {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ} (hW : W ⊆ H.V) :
    H.defic W + ∑ v ∈ W, H.deg v = 3 * W.card := by
  rw [defic, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  have : H.deg v ≤ 3 := (le_sup (f := H.deg) (hW hv)).trans hΔ
  omega

theorem defic_badComp {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ}
    (h : H.IsBadComp W) : H.defic W = 12 := by
  obtain ⟨hW, hc, hn⟩ := h
  have h1 := H.defic_add hΔ hW
  have h2 : ∑ v ∈ W, H.deg v = 6 * H.inside W := by
    rw [sum_deg_on, ← sum_inter_inside]
    refine (sum_subset (filter_subset _ _) fun e he hn => ?_).symm
    rw [card_eq_zero]
    by_contra hne
    exact hn (mem_filter.2 ⟨he, hc e he (nonempty_of_ne_empty hne)⟩)
  omega

theorem defic_badPendant {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ}
    (h : H.IsBadPendant W) : H.defic W = 11 := by
  obtain ⟨hW, ⟨f, hf, hfW, hf1, hc⟩, hn⟩ := h
  have h1 := H.defic_add hΔ hW
  have h2 : ∑ v ∈ W, H.deg v = 6 * H.inside W + 1 := by
    rw [sum_deg_on, ← sum_inter_inside, ← hf1]
    have hnot : f ∉ H.E.filter fun e => e ⊆ W := fun h => hfW (mem_filter.1 h).2
    rw [add_comm, ← sum_insert (f := fun e => (e ∩ W).card) hnot]
    refine (sum_subset (insert_subset hf (filter_subset _ _)) fun e he hn => ?_).symm
    rw [card_eq_zero]
    by_contra hne
    rcases hc e he (nonempty_of_ne_empty hne) with h | rfl
    · exact hn (mem_insert_of_mem (mem_filter.2 ⟨he, h⟩))
    · exact hn (mem_insert_self _ _)
  omega

theorem fSB_bound {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ} (hW : W ⊆ H.V)
    (h9 : W.card = 9) : 9 * fSB (W.filter fun v => H.deg v = 2).card ≤ 4 * H.defic W := by
  have hr : (W.filter fun v => H.deg v = 2).card ≤ H.defic W := by
    rw [card_eq_sum_ones, sum_filter, defic]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h <;> omega
  have h : ∀ r, r ≤ 9 → 9 * fSB r ≤ 4 * r := by
    intro r hr
    interval_cases r <;> simp [fSB]
  have hle : (W.filter fun v : ℕ => H.deg v = 2).card ≤ W.card := card_filter_le W _
  have := h _ (hle.trans h9.le)
  omega

/-- **`6 τ ≤ n + m`** for 6-uniform hypergraphs with `Δ ≤ 3`, from Theorem 9 -/
theorem six_τ_le_of_HY9 (h9 : HY_Thm9) : HY_Thm9_consequence := by
  intro H hΔ
  obtain ⟨B, P, S, hB, hP, hS, hBP, hBPS, hdisj, hb⟩ := h9 H hΔ
  -- the deficiencies of the disjoint pieces add up to at most that of `H`
  have hsubV : ∀ W ∈ B ∪ P ∪ S, W ⊆ H.V := by
    intro W hW
    rcases mem_union.1 hW with h | h
    · rcases mem_union.1 h with h | h
      exacts [(hB W h).1, (hP W h).1]
    · exact (hS W h).1
  have htot : ∑ W ∈ B ∪ P ∪ S, H.defic W ≤ H.defic H.V := by
    have h1 : ∑ v ∈ (B ∪ P ∪ S).biUnion id, (3 - H.deg v) = ∑ W ∈ B ∪ P ∪ S, H.defic W :=
      sum_biUnion hdisj
    rw [← h1]
    exact sum_le_sum_of_subset (biUnion_subset.2 hsubV)
  rw [sum_union hBPS, sum_union hBP] at htot
  have e1 : ∑ W ∈ B, H.defic W = 12 * B.card := by
    rw [sum_congr rfl fun W hW => defic_badComp hΔ (hB W hW), sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ W ∈ P, H.defic W = 11 * P.card := by
    rw [sum_congr rfl fun W hW => defic_badPendant hΔ (hP W hW), sum_const, smul_eq_mul, mul_comm]
  have e3 : 9 * ∑ W ∈ S, fSB (W.filter fun v => H.deg v = 2).card ≤
      4 * ∑ W ∈ S, H.defic W := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun W hW => fSB_bound hΔ (hS W hW).1 (hS W hW).2
  have hV := H.defic_add hΔ (subset_refl H.V)
  have hm : ∑ v ∈ H.V, H.deg v = 6 * H.E.card := by
    rw [sum_deg_on, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => by rw [inter_eq_left.2 (H.subset e he), H.uniform e he]
  omega

/-- `θ₃,₇ ≤ 67/294`, conditional only on Theorem 9 -/
theorem theta37_le_of_HY9 (h9 : HY_Thm9) : sSup ratios37 ≤ 67 / 294 :=
  theta37_le_of_HY (six_τ_le_of_HY9 h9)

end HypergraphK
