import Hypergraph5.Theorems
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finite.Card
import Mathlib.Data.Set.Countable
import Mathlib.Combinatorics.Enumerative.DoubleCounting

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
