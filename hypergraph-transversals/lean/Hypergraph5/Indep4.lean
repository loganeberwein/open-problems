import Hypergraph5.Theorems
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Data.Set.Countable
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The independent-set criterion: `84 τ ≤ 15 n + 17 m` and `66 τ ≤ 12 n + 13 m`

`Q` is the set of vertices of degree at least 4. If `Δ ≤ 4` and `X ⊆ Q` is independent with `s`
elements then `18 τ ≤ 3 n + 4 m - s` (apply `theorem1` to `H - X`). A maximum such `X` is large
when the pairwise adjacent subsets of `Q` are small.
-/

namespace Hypergraph

open Finset

variable (H : Hypergraph)

def Adj (x y : ℕ) : Prop := ∃ e ∈ H.E, x ∈ e ∧ y ∈ e

instance : DecidableRel H.Adj := fun x y => by unfold Adj; infer_instance

def Q : Finset ℕ := H.V.filter fun v => 4 ≤ H.deg v

/-- the edges meeting `S` -/
def hit (S : Finset ℕ) : Finset (Finset ℕ) := H.E.filter fun e => (e ∩ S).Nonempty

/-- the vertices outside `S` all of whose edges meet `S` -/
def lost (S : Finset ℕ) : Finset ℕ :=
  (H.V \ S).filter fun v => ∀ e ∈ H.E, v ∈ e → (e ∩ S).Nonempty

/-- delete `S` together with the vertices it leaves isolated -/
def cut (S : Finset ℕ) : Hypergraph := H.restrict (H.V \ (S ∪ H.lost S))

theorem cut_E (S : Finset ℕ) : (H.cut S).E = H.E.filter fun e => ¬ (e ∩ S).Nonempty := by
  ext e
  change e ∈ H.E.filter (fun e => e ⊆ H.V \ (S ∪ H.lost S)) ↔ _
  simp only [mem_filter]
  refine and_congr_right fun he => ⟨fun h hne => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    rw [mem_inter] at hx
    exact (mem_sdiff.1 (h hx.1)).2 (mem_union_left _ hx.2)
  · refine mem_sdiff.2 ⟨H.subset e he hx, fun hu => h ?_⟩
    rcases mem_union.1 hu with hS | hl
    · exact ⟨x, mem_inter.2 ⟨hx, hS⟩⟩
    · exact (mem_filter.1 hl).2 e he hx

theorem cut_card_E (S : Finset ℕ) : (H.cut S).E.card + (H.hit S).card = H.E.card := by
  rw [cut_E, hit, add_comm]
  exact card_filter_add_card_filter_not _

theorem cut_card_V {S : Finset ℕ} (hS : S ⊆ H.V) :
    (H.cut S).V.card + (S.card + (H.lost S).card) = H.V.card := by
  have hd : Disjoint S (H.lost S) :=
    disjoint_left.2 fun x hx hl => (mem_sdiff.1 (mem_filter.1 hl).1).2 hx
  have hsub : S ∪ H.lost S ⊆ H.V :=
    union_subset hS ((filter_subset _ _).trans sdiff_subset)
  rw [← card_union_of_disjoint hd]
  exact card_sdiff_add_card_eq_card hsub

theorem τ_le_cut {S : Finset ℕ} (hS : S ⊆ H.V) : H.τ ≤ (H.cut S).τ + S.card := by
  obtain ⟨T, hT, hc⟩ := (H.cut S).exists_minT
  have h : H.IsTransversal (T ∪ S) := by
    refine ⟨union_subset (hT.1.trans sdiff_subset) hS, fun e he => ?_⟩
    by_cases hne : (e ∩ S).Nonempty
    · exact hne.mono (inter_subset_inter_left subset_union_right)
    · have : e ∈ (H.cut S).E := by rw [cut_E]; exact mem_filter.2 ⟨he, hne⟩
      exact (hT.2 e this).mono (inter_subset_inter_left subset_union_left)
  have := τ_le h
  have := card_union_le T S
  omega

/-! ## The counting argument -/

/-- If every pairwise adjacent subset of `Q`, of the kind produced by a maximum independent set,
has at most `K` elements, then some independent `X ⊆ Q` has `2 |Q| ≤ (17 + K) |X|`. -/
theorem exists_indep_Q (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : ∀ P ⊆ H.Q, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y) → P.card ≤ K) :
    ∃ X ⊆ H.Q, (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ H.Adj x y) ∧ 2 * H.Q.card ≤ (17 + K) * X.card := by
  have symm : ∀ x y, H.Adj x y → H.Adj y x := fun x y ⟨e, he, hx, hy⟩ => ⟨e, he, hy, hx⟩
  let I := H.Q.powerset.filter fun X => ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ H.Adj x y
  have hI : I.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  obtain ⟨X, hXI, hmax⟩ := exists_max_image I card hI
  obtain ⟨hXQ, hind⟩ := mem_filter.1 hXI
  rw [mem_powerset] at hXQ
  refine ⟨X, hXQ, hind, ?_⟩
  set N : ℕ → Finset ℕ := fun y => X.filter fun x => H.Adj x y with hN
  set R := H.Q \ X with hR
  -- every vertex of `Q` outside `X` has a neighbour in `X`
  have hpos : ∀ y ∈ R, 1 ≤ (N y).card := by
    intro y hy
    rw [hR, mem_sdiff] at hy
    by_contra h0
    have h0 : ∀ x ∈ X, ¬ H.Adj x y := fun x hx ha => h0 (card_pos.2 ⟨x, mem_filter.2 ⟨hx, ha⟩⟩)
    have hmem : insert y X ∈ I := by
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hy.1 hXQ), fun a ha b hb hab => ?_⟩
      rcases mem_insert.1 ha with h | h <;> rcases mem_insert.1 hb with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · exact fun hadj => h0 b h' (symm _ _ (h ▸ hadj))
      · exact fun hadj => h0 a h (h' ▸ hadj)
      · exact hind a h b h' hab
    have := hmax _ hmem
    rw [card_insert_of_notMem hy.2] at this
    omega
  -- the private neighbours of `x` are few
  have hpriv : ∀ x ∈ X, (R.filter fun y => N y = {x}).card ≤ K - 1 := by
    intro x hx
    set P := R.filter fun y => N y = {x} with hP
    have hxP : x ∉ P := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 hx
    have hxy : ∀ y ∈ P, H.Adj x y := fun y hy => by
      have : x ∈ N y := by rw [(mem_filter.1 hy).2]; exact mem_singleton_self _
      exact (mem_filter.1 this).2
    have hyz : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → H.Adj y z := by
      intro y hy z hz hne
      by_contra hna
      obtain ⟨hyR, hyN⟩ := mem_filter.1 hy
      obtain ⟨hzR, hzN⟩ := mem_filter.1 hz
      rw [hR, mem_sdiff] at hyR hzR
      have hfar : ∀ w, N w = {x} → ∀ a ∈ X.erase x, ¬ H.Adj a w := by
        intro w hw a ha hadj
        rw [mem_erase] at ha
        have : a ∈ N w := mem_filter.2 ⟨ha.2, hadj⟩
        rw [hw, mem_singleton] at this
        exact ha.1 this
      have hmem : insert y (insert z (X.erase x)) ∈ I := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hyR.1 (insert_subset hzR.1
          ((erase_subset _ _).trans hXQ))), fun a ha b hb hab => ?_⟩
        simp only [mem_insert] at ha hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha, hb]; exact hna
        · rw [ha]; exact fun h => hfar y hyN b hb (symm _ _ h)
        · rw [ha, hb]; exact fun h => hna (symm _ _ h)
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha]; exact fun h => hfar z hzN b hb (symm _ _ h)
        · rw [hb]; exact hfar y hyN a ha
        · rw [hb]; exact hfar z hzN a ha
        · exact hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
      have h1 := hmax _ hmem
      have hz' : z ∉ X.erase x := fun h => hzR.2 (mem_of_mem_erase h)
      have hy' : y ∉ insert z (X.erase x) := by
        rw [mem_insert]
        rintro (h | h)
        exacts [hne h, hyR.2 (mem_of_mem_erase h)]
      rw [card_insert_of_notMem hy', card_insert_of_notMem hz', card_erase_of_mem hx] at h1
      have := card_pos.2 ⟨x, hx⟩
      omega
    have := hK (insert x P) (insert_subset (hXQ hx)
        ((filter_subset _ _).trans (hR ▸ sdiff_subset))) (by
      intro a ha b hb hab
      rcases mem_insert.1 ha with h | h <;> rcases mem_insert.1 hb with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · exact h ▸ hxy b h'
      · exact h' ▸ symm _ _ (hxy a h)
      · exact hyz a h b h' hab)
    rw [card_insert_of_notMem hxP] at this
    omega
  -- at most `16 |X|` adjacencies between `X` and the rest
  have htot : ∑ y ∈ R, (N y).card ≤ 16 * X.card := by
    have h1 : ∑ y ∈ R, (N y).card = ∑ x ∈ X, (R.filter fun y => H.Adj x y).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x y => H.Adj x y)
        (s := X) (t := R)).symm
    rw [h1, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hsub : (R.filter fun y => H.Adj x y) ⊆
        (H.E.filter fun e => x ∈ e).biUnion fun e => e.erase x := by
      intro y hy
      obtain ⟨hyR, e, he, hxe, hye⟩ := mem_filter.1 hy
      refine mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hxe⟩, mem_erase.2 ⟨?_, hye⟩⟩
      rintro rfl
      exact (mem_sdiff.1 hyR).2 hx
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have h4 : ∀ e ∈ H.E.filter (fun e => x ∈ e), (e.erase x).card = 4 := fun e he => by
      rw [mem_filter] at he
      rw [card_erase_of_mem he.2, H.uniform e he.1]
    rw [sum_congr rfl h4, sum_const, smul_eq_mul]
    have : H.deg x ≤ 4 := hΔ x (mem_filter.1 (hXQ hx)).1
    unfold deg at this
    omega
  set one := R.filter fun y => (N y).card = 1 with hone
  have hc : one.card ≤ (K - 1) * X.card := by
    have hsub : one ⊆ X.biUnion fun x => R.filter fun y => N y = {x} := by
      intro y hy
      obtain ⟨hyR, h1⟩ := mem_filter.1 hy
      obtain ⟨x, hx⟩ := card_eq_one.1 h1
      have : x ∈ N y := by rw [hx]; exact mem_singleton_self _
      exact mem_biUnion.2 ⟨x, (mem_filter.1 this).1, mem_filter.2 ⟨hyR, hx⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hpriv
  have h2 : 2 * R.card ≤ ∑ y ∈ R, (N y).card + one.card := by
    rw [hone, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have := hpos y hy
    split_ifs <;> omega
  have hsplit : R.card + X.card = H.Q.card := card_sdiff_add_card_eq_card hXQ
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  have e1 : (17 + (k + 1)) * X.card = 18 * X.card + k * X.card := by ring
  rw [e1]
  omega

/-- the criterion: an independent set of degree-4 vertices improves `theorem1` -/
theorem criterion (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4) {X : Finset ℕ} (hX : X ⊆ H.Q)
    (hind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ H.Adj x y) :
    18 * H.τ + X.card ≤ 3 * H.V.card + 4 * H.E.card := by
  have hXV : X ⊆ H.V := hX.trans (filter_subset _ _)
  have hhit : (H.hit X).card = 4 * X.card := by
    have h : H.hit X = X.biUnion fun x => H.E.filter fun e => x ∈ e := by
      ext e
      simp only [hit, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨he, x, hx⟩
        rw [mem_inter] at hx
        exact ⟨x, hx.2, he, hx.1⟩
      · rintro ⟨x, hx, he, hxe⟩
        exact ⟨he, x, mem_inter.2 ⟨hxe, hx⟩⟩
    rw [h, card_biUnion, mul_comm, ← smul_eq_mul, ← sum_const]
    · refine sum_congr rfl fun x hx => ?_
      have h1 := hΔ x (hXV hx)
      have h2 := (mem_filter.1 (hX hx)).2
      unfold deg at h1 h2
      omega
    · intro x hx y hy hxy
      refine disjoint_left.2 fun e he he' => hind x hx y hy hxy ?_
      rw [mem_filter] at he he'
      exact ⟨e, he.1, he.2, he'.2⟩
  have h1 := H.τ_le_cut hXV
  have h2 := (H.cut X).theorem1
  have h3 := H.cut_card_V hXV
  have h4 := H.cut_card_E X
  omega

/-- `5 m ≤ 3 n + |Q|` when `Δ ≤ 4` -/
theorem five_E_le (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4) : 5 * H.E.card ≤ 3 * H.V.card + H.Q.card := by
  have h : ∑ v ∈ H.V, H.deg v ≤ ∑ v ∈ H.V, (3 + if 4 ≤ H.deg v then 1 else 0) :=
    sum_le_sum fun v hv => by
      have := hΔ v hv
      split_ifs <;> omega
  rw [sum_deg, sum_add_distrib, sum_const, smul_eq_mul, ← card_filter] at h
  unfold Q
  omega

/-! ## Theorem B -/

/-- no three vertices of degree at least 4 are pairwise joined through three distinct edges -/
def NoTriangle : Prop :=
  ∀ x ∈ H.Q, ∀ y ∈ H.Q, ∀ z ∈ H.Q, x ≠ y → y ≠ z → x ≠ z →
    ∀ e₁ ∈ H.E, ∀ e₂ ∈ H.E, ∀ e₃ ∈ H.E, x ∈ e₁ → y ∈ e₁ → y ∈ e₂ → z ∈ e₂ →
      x ∈ e₃ → z ∈ e₃ → e₁ = e₂ ∨ e₂ = e₃ ∨ e₁ = e₃

theorem clique_le_five (ht : H.NoTriangle) (P : Finset ℕ) (hP : P ⊆ H.Q)
    (hadj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y) : P.card ≤ 5 := by
  by_contra h6
  obtain ⟨a, ha⟩ : P.Nonempty := card_pos.1 (by omega)
  obtain ⟨b, hb, hba⟩ := exists_mem_ne (show 1 < P.card by omega) a
  obtain ⟨e0, he0, -, -⟩ := hadj a ha b hb hba.symm
  obtain ⟨e, he, hmax⟩ := exists_max_image H.E (fun e => (e ∩ P).card) ⟨e0, he0⟩
  have h2 : 1 < (e ∩ P).card := by
    obtain ⟨f, hf, haf, hbf⟩ := hadj a ha b hb hba.symm
    exact lt_of_lt_of_le (one_lt_card.2 ⟨a, mem_inter.2 ⟨haf, ha⟩, b, mem_inter.2 ⟨hbf, hb⟩,
      hba.symm⟩) (hmax f hf)
  obtain ⟨z, hz, hze⟩ : ∃ z ∈ P, z ∉ e := by
    by_contra hc
    push Not at hc
    have h1 := card_le_card (show P ⊆ e from hc)
    have h3 := H.uniform e he
    omega
  obtain ⟨c, hc⟩ : (e ∩ P).Nonempty := card_pos.1 (by omega)
  rw [mem_inter] at hc
  have hzc : c ≠ z := fun h => hze (h ▸ hc.1)
  obtain ⟨f, hf, hcf, hzf⟩ := hadj c hc.2 z hz hzc
  have hsub : insert z (e ∩ P) ⊆ f ∩ P := by
    refine insert_subset (mem_inter.2 ⟨hzf, hz⟩) fun d hd => ?_
    rw [mem_inter] at hd
    refine mem_inter.2 ⟨?_, hd.2⟩
    by_cases hdc : d = c
    · exact hdc ▸ hcf
    have hdz : d ≠ z := fun h => hze (h ▸ hd.1)
    obtain ⟨g, hg, hdg, hzg⟩ := hadj d hd.2 z hz hdz
    have hef : e ≠ f := fun h => hze (h ▸ hzf)
    have heg : e ≠ g := fun h => hze (h ▸ hzg)
    rcases ht c (hP hc.2) d (hP hd.2) z (hP hz) (Ne.symm hdc) hdz hzc e he g hg f hf
      hc.1 hd.1 hdg hzg hcf hzf with h | h | h
    exacts [absurd h heg, h ▸ hdg, absurd h hef]
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (fun h => hze (mem_inter.1 h).1)] at h1
  have := hmax f hf
  omega

theorem NoTriangle.delV {H : Hypergraph} (h : H.NoTriangle) (v : ℕ) : (H.delV v).NoTriangle := by
  have hQ : ∀ x ∈ (H.delV v).Q, x ∈ H.Q := by
    intro x hx
    obtain ⟨hxV, hd⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_of_mem_erase hxV, hd.trans (card_le_card ?_)⟩
    exact filter_subset_filter _ (filter_subset _ _)
  intro x hx y hy z hz hxy hyz hxz e₁ h1 e₂ h2 e₃ h3
  exact h x (hQ x hx) y (hQ y hy) z (hQ z hz) hxy hyz hxz e₁ (mem_filter.1 h1).1 e₂
    (mem_filter.1 h2).1 e₃ (mem_filter.1 h3).1

theorem delV_card_E (v : ℕ) : (H.delV v).E.card + H.deg v = H.E.card := by
  change (H.E.filter fun e => v ∉ e).card + (H.E.filter fun e => v ∈ e).card = _
  rw [add_comm]
  exact card_filter_add_card_filter_not _

/-- **Theorem B** -/
theorem theoremB (H : Hypergraph) (ht : H.NoTriangle) :
    66 * H.τ ≤ 12 * H.V.card + 13 * H.E.card := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    by_cases hΔ : ∀ v ∈ H.V, H.deg v ≤ 4
    · obtain ⟨X, hXQ, hind, hX⟩ := H.exists_indep_Q hΔ 5 (by omega) (H.clique_le_five ht)
      have h1 := H.criterion hΔ hXQ hind
      have h2 := H.five_E_le hΔ
      omega
    · push Not at hΔ
      obtain ⟨v, hv, hd⟩ := hΔ
      have hlt : (H.delV v).V.card < H.V.card := card_erase_lt_of_mem hv
      have h1 := ih _ hlt (H.delV v) (ht.delV v) rfl
      have h2 := H.τ_le_delV hv
      have h3 := H.delV_card_E v
      have h4 : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
      omega

/-! ## Theorem A -/

/-- The finite statement behind Theorem A: among twelve pairwise intersecting 4-sets, no point in
more than five of them, some at most four form a reducible configuration. -/
def NoTwelve : Prop :=
  ∀ F : Finset (Finset ℕ), F.card = 12 → (∀ A ∈ F, A.card = 4) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) → (∀ p, (F.filter fun A => p ∈ A).card ≤ 5) →
    ∃ S ⊆ F, S.Nonempty ∧ S.card ≤ 4 ∧
      84 * S.card ≤ 15 * (F.filter fun A => A ⊆ S.biUnion id).card + 17 * (S.biUnion id).card

/-! ### The case of maximum degree four -/

section DegreeFour

variable (G : Finset (Finset ℕ)) {V : Finset ℕ}

private lemma sum_card_eq_sum_mult (h : ∀ A ∈ G, A ⊆ V) :
    ∑ A ∈ G, A.card = ∑ p ∈ V, (G.filter fun A => p ∈ A).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (A : Finset ℕ) p => p ∈ A) (s := G) (t := V)
  refine Eq.trans (sum_congr rfl fun A hA => ?_) this
  rw [bipartiteAbove, filter_mem_eq_inter, inter_eq_right.2 (h A hA)]

private lemma sum_inter_eq_sum_mult (h : ∀ A ∈ G, A ⊆ V) :
    ∑ A ∈ G, ∑ B ∈ G.erase A, (A ∩ B).card =
      ∑ p ∈ V, (G.filter fun A => p ∈ A).card * ((G.filter fun A => p ∈ A).card - 1) := by
  have h1 : ∀ A ∈ G, ∑ B ∈ G.erase A, (A ∩ B).card =
      ∑ p ∈ A, ((G.filter fun B => p ∈ B).card - 1) := by
    intro A hA
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (B : Finset ℕ) p => p ∈ B) (s := G.erase A) (t := A)
    refine Eq.trans (sum_congr rfl fun B _ => ?_) (this.trans (sum_congr rfl fun p hp => ?_))
    · rw [bipartiteAbove, filter_mem_eq_inter]
    · rw [bipartiteBelow, filter_erase, card_erase_of_mem (mem_filter.2 ⟨hA, hp⟩)]
  rw [sum_congr rfl h1, sum_comm' (s' := fun p => G.filter fun A => p ∈ A) (t' := V)]
  · exact sum_congr rfl fun p _ => by rw [sum_const, smul_eq_mul]
  · intro A p
    simp only [mem_filter]
    exact ⟨fun ⟨hA, hp⟩ => ⟨⟨hA, hp⟩, h A hA hp⟩, fun ⟨⟨hA, hp⟩, _⟩ => ⟨hA, hp⟩⟩

/-! #### Petals: four members through one point -/

private lemma petal_sum {S : Finset (Finset ℕ)} {p : ℕ} (hSc : S.card = 4)
    (h4 : ∀ A ∈ S, A.card = 4) (hp : ∀ A ∈ S, p ∈ A) :
    ∑ x ∈ (S.biUnion id).erase p, (S.filter fun A => x ∈ A).card = 12 ∧
      (S.biUnion id).card = ((S.biUnion id).erase p).card + 1 ∧
      ∑ x ∈ (S.biUnion id).erase p, ((S.filter fun A => x ∈ A).card - 1) +
        ((S.biUnion id).erase p).card = 12 := by
  have hpU : p ∈ S.biUnion id := by
    obtain ⟨A, hA⟩ := card_pos.1 (show 0 < S.card by omega)
    exact mem_biUnion.2 ⟨A, hA, hp A hA⟩
  have h1 : ∑ x ∈ (S.biUnion id).erase p, (S.filter fun A => x ∈ A).card = 12 := by
    have h16 : ∑ x ∈ S.biUnion id, (S.filter fun A => x ∈ A).card = 16 := by
      rw [← sum_card_eq_sum_mult S fun A hA => subset_biUnion_of_mem id hA,
        sum_congr rfl (g := fun _ => 4) h4, sum_const, hSc, smul_eq_mul]
    have hmp : (S.filter fun A => p ∈ A).card = 4 := by rw [filter_true_of_mem hp, hSc]
    rw [← sum_erase_add _ _ hpU, hmp] at h16
    omega
  refine ⟨h1, (card_erase_add_one hpU).symm, ?_⟩
  rw [card_eq_sum_ones, ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun x hx => ?_) h1
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 (mem_of_mem_erase hx)
  have : 0 < (S.filter fun A => x ∈ A).card := card_pos.2 ⟨A, mem_filter.2 ⟨hA, hxA⟩⟩
  omega

/-- A 4-set avoiding `p` that meets all four petals and is not inside their union has a point in
two petals. -/
private lemma petal_escape {S : Finset (Finset ℕ)} {p : ℕ} {B : Finset ℕ} (hSc : S.card = 4)
    (hB : B.card = 4) (hpB : p ∉ B)
    (hmeet : ∀ A ∈ S, (B ∩ A).Nonempty) (hBU : ¬ B ⊆ S.biUnion id) :
    ∃ x ∈ B, x ∈ (S.biUnion id).erase p ∧ 2 ≤ (S.filter fun A => x ∈ A).card := by
  by_contra hcon
  push Not at hcon
  have hmeet' : ∀ A ∈ S, ∃ x, x ∈ B ∧ x ∈ A := fun A hA => by
    obtain ⟨x, hx⟩ := hmeet A hA
    exact ⟨x, mem_inter.1 hx⟩
  choose! f hfB hfA using hmeet'
  have hfU : ∀ A ∈ S, f A ∈ (S.biUnion id).erase p := fun A hA =>
    mem_erase.2 ⟨fun h => hpB (h ▸ hfB A hA), mem_biUnion.2 ⟨A, hA, hfA A hA⟩⟩
  have hfinj : Set.InjOn f S := by
    intro A hA A' hA' hff
    by_contra hne
    have := hcon (f A) (hfB A hA) (hfU A hA)
    have h2 : 1 < (S.filter fun C => f A ∈ C).card :=
      one_lt_card.2 ⟨A, mem_filter.2 ⟨hA, hfA A hA⟩, A',
        mem_filter.2 ⟨hA', hff ▸ hfA A' hA'⟩, hne⟩
    omega
  have himg : S.image f = B := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 hx
      exact hfB A hA
    · rw [card_image_of_injOn hfinj, hSc, hB]
  refine hBU fun x hx => ?_
  rw [← himg] at hx
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hx
  exact mem_of_mem_erase (hfU A hA)

private lemma card_inside {F S : Finset (Finset ℕ)} (h12 : F.card = 12) {k : ℕ}
    (h : (F.filter fun A => ¬ A ⊆ S.biUnion id).card ≤ k) :
    12 - k ≤ (F.filter fun A => A ⊆ S.biUnion id).card := by
  have := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ S.biUnion id)
  omega

end DegreeFour

/-- **`NoTwelve` when every point lies in at most four members.** -/
theorem noTwelve_maxDegree_four (F : Finset (Finset ℕ)) (h12 : F.card = 12)
    (h4 : ∀ A ∈ F, A.card = 4) (hI : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 4) :
    ∃ S ⊆ F, S.Nonempty ∧ S.card ≤ 4 ∧
      84 * S.card ≤ 15 * (F.filter fun A => A ⊆ S.biUnion id).card + 17 * (S.biUnion id).card := by
  classical
  set V := F.biUnion id with hV
  have hFV : ∀ A ∈ F, A ⊆ V := fun A hA => subset_biUnion_of_mem id hA
  set d : ℕ → ℕ := fun p => (F.filter fun A => p ∈ A).card with hdd
  set Q := V.filter fun p => d p = 4 with hQ
  -- the excess of the intersections over 1
  set e : Finset ℕ → Finset ℕ → ℕ := fun A B => (A ∩ B).card - 1 with he
  have hpos : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).card = e A B + 1 := fun A hA B hB => by
    have := card_pos.2 (hI A hA B hB); simp only [he]; omega
  set X := ∑ A ∈ F, ∑ B ∈ F.erase A, e A B with hX
  have hsum : ∑ p ∈ V, d p = 48 := by
    rw [← sum_card_eq_sum_mult F hFV, sum_congr rfl h4, sum_const, h12, smul_eq_mul]
  have hpairs : ∑ p ∈ V, d p * (d p - 1) = 132 + X := by
    rw [← sum_inter_eq_sum_mult F hFV]
    have : ∀ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card = 11 + ∑ B ∈ F.erase A, e A B := by
      intro A hA
      rw [sum_congr rfl fun B hB => hpos A hA B (mem_of_mem_erase hB), sum_add_distrib,
        sum_const, card_erase_of_mem hA, h12, smul_eq_mul]
      omega
    rw [sum_congr rfl this, sum_add_distrib, sum_const, h12, smul_eq_mul]
  have hX12 : X ≤ 12 := by
    have : ∑ p ∈ V, d p * (d p - 1) ≤ ∑ p ∈ V, 3 * d p := by
      refine sum_le_sum fun p _ => ?_
      rw [mul_comm 3]
      exact Nat.mul_le_mul_left _ (by have := hd p; simp only [hdd]; omega)
    rw [hpairs, ← mul_sum, hsum] at this
    omega
  have hQbig : 36 + X ≤ 4 * Q.card := by
    have : ∑ p ∈ V, d p * (d p - 1) ≤ ∑ p ∈ V, (2 * d p + if d p = 4 then 4 else 0) := by
      refine sum_le_sum fun p _ => ?_
      have h := hd p
      change d p ≤ 4 at h
      generalize d p = k at h ⊢
      interval_cases k <;> simp
    rw [hpairs, sum_add_distrib, ← mul_sum, hsum, ← sum_filter, sum_const, smul_eq_mul,
      ← hQ] at this
    omega
  -- a point of degree four whose petals overlap at most once
  have key : ∃ p ∈ Q, 11 ≤ (((F.filter fun A => p ∈ A).biUnion id).erase p).card := by
    by_contra hno
    push Not at hno
    have hone : ∀ p ∈ Q, 4 ≤ ∑ A ∈ F.filter (fun A => p ∈ A),
        ∑ B ∈ (F.filter fun A => p ∈ A).erase A, e A B := by
      intro p hp
      set S := F.filter fun A => p ∈ A with hS
      set T := S.image fun A => A.erase p with hT
      have hinj : Set.InjOn (fun A : Finset ℕ => A.erase p) S := by
        intro A hA B hB hAB
        have hpA := (mem_filter.1 hA).2
        have hpB := (mem_filter.1 hB).2
        rw [← insert_erase hpA, ← insert_erase hpB]
        exact congrArg (insert p) hAB
      have hSc : S.card = 4 := (mem_filter.1 hp).2
      have hTU : T.biUnion id = (S.biUnion id).erase p := by
        ext x
        simp only [hT, mem_biUnion, mem_image, mem_erase, id]
        constructor
        · rintro ⟨_, ⟨A, hA, rfl⟩, hx⟩
          exact ⟨(mem_erase.1 hx).1, A, hA, (mem_erase.1 hx).2⟩
        · rintro ⟨hxp, A, hA, hx⟩
          exact ⟨_, ⟨A, hA, rfl⟩, mem_erase.2 ⟨hxp, hx⟩⟩
      have hsz : ∑ A ∈ T, A.card = 12 := by
        rw [hT, sum_image hinj]
        rw [sum_congr rfl (g := fun _ => 3) fun A hA => ?_, sum_const, hSc, smul_eq_mul]
        rw [card_erase_of_mem (mem_filter.1 hA).2, h4 A (mem_filter.1 hA).1]
      have hTsub : ∀ A ∈ T, A ⊆ T.biUnion id := fun A hA => subset_biUnion_of_mem id hA
      have hbound : 2 * ∑ A ∈ T, A.card ≤
          2 * (T.biUnion id).card + ∑ A ∈ T, ∑ B ∈ T.erase A, (A ∩ B).card := by
        rw [sum_card_eq_sum_mult T hTsub, sum_inter_eq_sum_mult T hTsub, mul_sum,
          card_eq_sum_ones (T.biUnion id), mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        generalize (T.filter fun A => x ∈ A).card = k
        rcases k with _ | _ | k
        · simp
        · simp
        · simp only [Nat.add_sub_cancel]
          nlinarith [Nat.le_mul_self k]
      have hTe : ∑ A ∈ T, ∑ B ∈ T.erase A, (A ∩ B).card =
          ∑ A ∈ S, ∑ B ∈ S.erase A, e A B := by
        rw [hT, sum_image hinj]
        refine sum_congr rfl fun A hA => ?_
        have : (S.image fun A => A.erase p).erase (A.erase p) =
            (S.erase A).image fun A => A.erase p := by
          ext C
          simp only [mem_erase, mem_image]
          constructor
          · rintro ⟨hne, B, hB, rfl⟩
            exact ⟨B, ⟨fun h => hne (h ▸ rfl), hB⟩, rfl⟩
          · rintro ⟨B, ⟨hne, hB⟩, rfl⟩
            exact ⟨fun h => hne (hinj hB hA h), B, hB, rfl⟩
        rw [this, sum_image (hinj.mono (coe_subset.2 (erase_subset _ _)))]
        refine sum_congr rfl fun B hB => ?_
        have hpA := (mem_filter.1 hA).2
        have hpB := (mem_filter.1 (mem_of_mem_erase hB)).2
        have : A.erase p ∩ B.erase p = (A ∩ B).erase p := by
          ext x; simp only [mem_inter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_inter.2 ⟨hpA, hpB⟩)]
      have hlt := hno p hp
      rw [← hS, ← hTU] at hlt
      omega
    have h1 := card_nsmul_le_sum Q _ 4 hone
    have h2 : ∑ p ∈ Q, ∑ A ∈ F.filter (fun A => p ∈ A),
        ∑ B ∈ (F.filter fun A => p ∈ A).erase A, e A B ≤ 3 * X := by
      have hswap : ∑ p ∈ Q, ∑ A ∈ F.filter (fun A => p ∈ A),
          ∑ B ∈ (F.filter fun A => p ∈ A).erase A, e A B =
          ∑ A ∈ F, ∑ B ∈ F.erase A, (Q.filter fun p => p ∈ A ∧ p ∈ B).card * e A B := by
        rw [sum_comm' (t' := F) (s' := fun A => Q.filter fun p => p ∈ A)]
        · refine sum_congr rfl fun A _ => ?_
          rw [sum_comm' (t' := F.erase A)
            (s' := fun B => Q.filter fun p => p ∈ A ∧ p ∈ B)]
          · exact sum_congr rfl fun B _ => by rw [sum_const, smul_eq_mul]
          · intro p B
            simp only [mem_filter, mem_erase]
            tauto
        · intro p A
          simp only [mem_filter]
          tauto
      rw [hswap, hX, mul_sum]
      refine sum_le_sum fun A hA => ?_
      rw [mul_sum]
      refine sum_le_sum fun B hB => Nat.mul_le_mul_right _ ?_
      obtain ⟨hne, hB⟩ := mem_erase.1 hB
      have hsub : (Q.filter fun p => p ∈ A ∧ p ∈ B) ⊆ A ∩ B := fun p hp =>
        mem_inter.2 (mem_filter.1 hp).2
      have hlt : (A ∩ B).card < 4 := by
        rw [← h4 A hA]
        refine card_lt_card ⟨inter_subset_left, fun hc => hne ?_⟩
        exact (eq_of_subset_of_card_le (fun x hx => (mem_inter.1 (hc hx)).2)
          (by rw [h4 A hA, h4 B hB])).symm
      exact (card_le_card hsub).trans (by omega)
    rw [smul_eq_mul] at h1
    omega
  -- the four members through that point
  obtain ⟨p, hp, hbig⟩ := key
  set S := F.filter fun A => p ∈ A with hS
  have hSc : S.card = 4 := (mem_filter.1 hp).2
  have hSF : S ⊆ F := filter_subset _ _
  set U := (S.biUnion id).erase p with hU
  set m : ℕ → ℕ := fun x => (S.filter fun A => x ∈ A).card with hm
  have hpS : ∀ A ∈ S, p ∈ A := fun A hA => (mem_filter.1 hA).2
  obtain ⟨_, hh, hover⟩ := petal_sum hSc (fun A hA => h4 A (hSF hA)) hpS
  change (S.biUnion id).card = U.card + 1 at hh
  change ∑ x ∈ U, (m x - 1) + U.card = 12 at hover
  set D := U.filter fun x => 2 ≤ m x with hD
  have hDc : D.card ≤ ∑ x ∈ U, (m x - 1) := by
    rw [hD, card_filter]
    exact sum_le_sum fun x _ => by split <;> omega
  -- a member not inside the union contains a doubly covered point
  set O := F.filter fun A => ¬ A ⊆ S.biUnion id with hO
  have hOsub : O ⊆ D.biUnion fun x => (F.filter fun A => x ∈ A) \ S := by
    intro B hB
    obtain ⟨hBF, hBU⟩ := mem_filter.1 hB
    have hBS : B ∉ S := fun h => hBU (subset_biUnion_of_mem id h)
    have hpB : p ∉ B := fun h => hBS (mem_filter.2 ⟨hBF, h⟩)
    obtain ⟨x, hxB, hxU, hx2⟩ :=
      petal_escape hSc (h4 B hBF) hpB (fun A hA => hI B hBF A (hSF hA)) hBU
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨hxU, hx2⟩, mem_sdiff.2 ⟨mem_filter.2 ⟨hBF, hxB⟩, hBS⟩⟩
  have hOc : O.card ≤ D.card * 2 := by
    refine (card_le_card hOsub).trans (card_biUnion_le_card_mul _ _ _ fun x hx => ?_)
    have h2 : 2 ≤ m x := (mem_filter.1 hx).2
    have hSx : (F.filter fun A => x ∈ A) ∩ S = S.filter fun A => x ∈ A := by
      ext A
      simp only [mem_inter, mem_filter, hS]
      tauto
    have h3 := card_sdiff_add_card_inter (F.filter fun A => x ∈ A) S
    rw [hSx] at h3
    have h4' := hd x
    change _ + m x = _ at h3
    omega
  have hsplit := card_filter_add_card_filter_not (s := F) (fun A => A ⊆ S.biUnion id)
  rw [← hO, h12] at hsplit
  refine ⟨S, hSF, card_pos.1 (by omega), hSc.le, ?_⟩
  omega

/-! ### Lemmas for points in at most five members -/

/-- **N5.** A point in exactly four members whose petals overlap little. -/
theorem noTwelve_N5 (F : Finset (Finset ℕ)) (h12 : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hI : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 5)
    (q : ℕ) (S : Finset (Finset ℕ)) (hS : S = F.filter fun A => q ∈ A) (hSc : S.card = 4)
    (hov : ((S.biUnion id).erase q).card = 12 ∨ ((S.biUnion id).erase q).card = 11 ∨
      ((S.biUnion id).erase q).card = 10 ∧
        ∃ r ∈ (S.biUnion id).erase q, (S.filter fun A => r ∈ A).card = 3) :
    84 * S.card ≤ 15 * (F.filter fun A => A ⊆ S.biUnion id).card + 17 * (S.biUnion id).card := by
  classical
  have hSF : S ⊆ F := hS ▸ filter_subset _ _
  have hqS : ∀ A ∈ S, q ∈ A := fun A hA => by rw [hS] at hA; exact (mem_filter.1 hA).2
  obtain ⟨_, hh, hover⟩ := petal_sum hSc (fun A hA => h4 A (hSF hA)) hqS
  set U := (S.biUnion id).erase q with hU
  set m : ℕ → ℕ := fun x => (S.filter fun A => x ∈ A).card with hm
  change ∑ x ∈ U, (m x - 1) + U.card = 12 at hover
  -- members outside the union pass through a point of `D`
  have hout : ∀ D : Finset ℕ, (∀ x ∈ U, 2 ≤ m x → x ∈ D) →
      (F.filter fun A => ¬ A ⊆ S.biUnion id) ⊆
        D.biUnion fun x => (F.filter fun A => x ∈ A) \ S := by
    intro D hD B hB
    obtain ⟨hBF, hBU⟩ := mem_filter.1 hB
    have hBS : B ∉ S := fun h => hBU (subset_biUnion_of_mem id h)
    have hqB : q ∉ B := fun h => hBS (hS ▸ mem_filter.2 ⟨hBF, h⟩)
    obtain ⟨x, hxB, hxU, hx2⟩ :=
      petal_escape hSc (h4 B hBF) hqB (fun A hA => hI B hBF A (hSF hA)) hBU
    exact mem_biUnion.2 ⟨x, hD x hxU hx2, mem_sdiff.2 ⟨mem_filter.2 ⟨hBF, hxB⟩, hBS⟩⟩
  have hfur : ∀ x, ((F.filter fun A => x ∈ A) \ S).card + m x ≤ 5 := by
    intro x
    have hSx : (F.filter fun A => x ∈ A) ∩ S = S.filter fun A => x ∈ A := by
      ext A
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hSF h.1, h.2⟩, h.1⟩⟩
    have h3 := card_sdiff_add_card_inter (F.filter fun A => x ∈ A) S
    rw [hSx] at h3
    have := hd x
    change _ + m x = _ at h3
    omega
  -- one point carries the whole overlap
  have hsingle : ∀ r ∈ U, 12 - U.card = m r - 1 → ∀ x ∈ U, 2 ≤ m x → x = r := by
    intro r hr hrm x hx hx2
    by_contra hne
    have h1 := sum_le_sum_of_subset (f := fun y => m y - 1)
      (show ({x, r} : Finset ℕ) ⊆ U by simp [insert_subset_iff, hx, hr])
    rw [sum_pair hne] at h1
    omega
  rw [hSc, hh]
  rcases hov with h | h | ⟨h, r, hr, hr3⟩
  · have h0 := hout ∅ fun x hx hx2 => by
      have := single_le_sum (f := fun y => m y - 1) (fun _ _ => Nat.zero_le _) hx
      omega
    rw [biUnion_empty] at h0
    have := card_inside h12 (card_le_card h0)
    rw [card_empty] at this
    omega
  · have : ∃ r ∈ U, 2 ≤ m r := by
      by_contra hc
      push Not at hc
      have : ∑ x ∈ U, (m x - 1) = 0 := sum_eq_zero fun x hx => by have := hc x hx; omega
      omega
    obtain ⟨r, hr, hr2⟩ := this
    have hrm : m r - 1 = 1 := by
      have := single_le_sum (f := fun y => m y - 1) (fun _ _ => Nat.zero_le _) hr
      omega
    have h0 := hout {r} fun x hx hx2 => mem_singleton.2 (hsingle r hr (by omega) x hx hx2)
    rw [singleton_biUnion] at h0
    have h3 := hfur r
    have := card_inside h12 (k := 3) ((card_le_card h0).trans (by omega))
    omega
  · change m r = 3 at hr3
    have h0 := hout {r} fun x hx hx2 => mem_singleton.2 (hsingle r hr (by omega) x hx hx2)
    rw [singleton_biUnion] at h0
    have h3 := hfur r
    have := card_inside h12 (k := 2) ((card_le_card h0).trans (by omega))
    omega

/-- **N6.** A point in five members, four of whose petals overlap at most in one point of the
fifth. -/
theorem noTwelve_N6 (F : Finset (Finset ℕ)) (h12 : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hI : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 5)
    (p : ℕ) (hp5 : (F.filter fun A => p ∈ A).card = 5) (E : Finset ℕ)
    (hE : E ∈ F.filter fun A => p ∈ A) (S : Finset (Finset ℕ))
    (hS : S = (F.filter fun A => p ∈ A).erase E)
    (hov : ((S.biUnion id).erase p).card = 12 ∨ ((S.biUnion id).erase p).card = 11 ∧
      ∃ r ∈ (S.biUnion id).erase p, r ∈ E ∧ 2 ≤ (S.filter fun A => r ∈ A).card) :
    84 * S.card ≤ 15 * (F.filter fun A => A ⊆ S.biUnion id).card + 17 * (S.biUnion id).card := by
  classical
  have hSc : S.card = 4 := by rw [hS, card_erase_of_mem hE, hp5]
  have hSF : S ⊆ F := hS ▸ (erase_subset _ _).trans (filter_subset _ _)
  have hpS : ∀ A ∈ S, p ∈ A := fun A hA => by
    rw [hS] at hA; exact (mem_filter.1 (mem_of_mem_erase hA)).2
  obtain ⟨_, hh, hover⟩ := petal_sum hSc (fun A hA => h4 A (hSF hA)) hpS
  set U := (S.biUnion id).erase p with hU
  set m : ℕ → ℕ := fun x => (S.filter fun A => x ∈ A).card with hm
  change ∑ x ∈ U, (m x - 1) + U.card = 12 at hover
  have hout : ∀ D : Finset ℕ, (∀ x ∈ U, 2 ≤ m x → x ∈ D) →
      (F.filter fun A => ¬ A ⊆ S.biUnion id) ⊆
        insert E (D.biUnion fun x => (F.filter fun A => x ∈ A) \ insert E S) := by
    intro D hD B hB
    obtain ⟨hBF, hBU⟩ := mem_filter.1 hB
    by_cases hBE : B = E
    · exact mem_insert.2 (Or.inl hBE)
    have hBS : B ∉ S := fun h => hBU (subset_biUnion_of_mem id h)
    have hpB : p ∉ B := fun h => hBS (hS ▸ mem_erase.2 ⟨hBE, mem_filter.2 ⟨hBF, h⟩⟩)
    obtain ⟨x, hxB, hxU, hx2⟩ :=
      petal_escape hSc (h4 B hBF) hpB (fun A hA => hI B hBF A (hSF hA)) hBU
    refine mem_insert_of_mem (mem_biUnion.2 ⟨x, hD x hxU hx2,
      mem_sdiff.2 ⟨mem_filter.2 ⟨hBF, hxB⟩, ?_⟩⟩)
    rw [mem_insert, not_or]
    exact ⟨hBE, hBS⟩
  rw [hSc, hh]
  rcases hov with h | ⟨h, r, hr, hrE, hr2⟩
  · have h0 := hout ∅ fun x hx hx2 => by
      have := single_le_sum (f := fun y => m y - 1) (fun _ _ => Nat.zero_le _) hx
      omega
    rw [biUnion_empty] at h0
    have := card_inside h12 (k := 1) ((card_le_card h0).trans (by simp))
    omega
  · change 2 ≤ m r at hr2
    have h0 := hout {r} fun x hx hx2 => by
      refine mem_singleton.2 (by_contra fun hne => ?_)
      have h1 := sum_le_sum_of_subset (f := fun y => m y - 1)
        (show ({x, r} : Finset ℕ) ⊆ U by simp [insert_subset_iff, hx, hr])
      rw [sum_pair hne] at h1
      omega
    rw [singleton_biUnion] at h0
    have hsub : insert E (S.filter fun A => r ∈ A) ⊆ (F.filter fun A => r ∈ A) ∩ insert E S := by
      intro A hA
      rcases mem_insert.1 hA with rfl | hA
      · exact mem_inter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hE).1, hrE⟩, mem_insert_self _ _⟩
      · obtain ⟨hA, hrA⟩ := mem_filter.1 hA
        exact mem_inter.2 ⟨mem_filter.2 ⟨hSF hA, hrA⟩, mem_insert_of_mem hA⟩
    have hEnot : E ∉ S.filter fun A => r ∈ A := fun h =>
      (mem_erase.1 (hS ▸ (mem_filter.1 h).1)).1 rfl
    have h5 := card_le_card hsub
    rw [card_insert_of_notMem hEnot] at h5
    change m r + 1 ≤ _ at h5
    have h3 := card_sdiff_add_card_inter (F.filter fun A => r ∈ A) (insert E S)
    have h6 := hd r
    have h7 := (card_le_card h0).trans (card_insert_le _ _)
    have h8 : ((F.filter fun A => r ∈ A) \ insert E S).card ≤ 2 := by omega
    have := card_inside h12 (k := 3) (h7.trans (Nat.succ_le_succ h8))
    omega

/-- **N7.** Every member has at most one point lying in no other member. -/
theorem noTwelve_N7 (F : Finset (Finset ℕ)) (h12 : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hI : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 5)
    (A : Finset ℕ) (hA : A ∈ F) :
    (A.filter fun x => (F.filter fun B => x ∈ B).card = 1).card ≤ 1 := by
  classical
  set P := A.filter fun x => (F.filter fun B => x ∈ B).card = 1 with hP
  have hsub : F.erase A ⊆ (A \ P).biUnion fun x => (F.filter fun B => x ∈ B).erase A := by
    intro B hB
    obtain ⟨hne, hBF⟩ := mem_erase.1 hB
    obtain ⟨x, hx⟩ := hI A hA B hBF
    obtain ⟨hxA, hxB⟩ := mem_inter.1 hx
    refine mem_biUnion.2 ⟨x, mem_sdiff.2 ⟨hxA, fun hxP => hne ?_⟩,
      mem_erase.2 ⟨hne, mem_filter.2 ⟨hBF, hxB⟩⟩⟩
    obtain ⟨C, hC⟩ := card_eq_one.1 (mem_filter.1 hxP).2
    have h1 : B ∈ F.filter fun B => x ∈ B := mem_filter.2 ⟨hBF, hxB⟩
    have h2 : A ∈ F.filter fun B => x ∈ B := mem_filter.2 ⟨hA, hxA⟩
    rw [hC, mem_singleton] at h1 h2
    rw [h1, h2]
  have h := (card_le_card hsub).trans
    (card_biUnion_le_card_mul _ _ 4 fun x hx => by
      have := hd x
      rw [card_erase_of_mem (mem_filter.2 ⟨hA, (mem_sdiff.1 hx).1⟩)]
      omega)
  have hPA : P ⊆ A := filter_subset _ _
  rw [card_erase_of_mem hA, h12, card_sdiff_of_subset hPA, h4 A hA] at h
  change P.card ≤ 1
  omega

end Hypergraph
