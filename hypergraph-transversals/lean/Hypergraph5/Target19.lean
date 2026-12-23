import Hypergraph5.Theorems
import Hypergraph5.Target3

/-!
# Target 19: partial results towards the Henning–Yeo bound `44 τ ≤ 9 n + 7 m`
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- the number of vertices of degree 4 -/
def n₄ (H : Hypergraph) : ℕ := (H.V.filter fun v => H.deg v = 4).card

/-- the deficiency `Σ_v max(0, 3 − d(v))` (truncated subtraction in `ℕ`) -/
def D₃ (H : Hypergraph) : ℕ := ∑ v ∈ H.V, (3 - H.deg v)

theorem five_mul_card_E_add_D₃ (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    5 * H.E.card + H.D₃ = 3 * H.V.card + H.n₄ := by
  have h : ∑ v ∈ H.V, (H.deg v + (3 - H.deg v))
      = ∑ v ∈ H.V, (3 + if H.deg v = 4 then 1 else 0) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have := h4 v hv
    split <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, H.sum_deg, Finset.sum_const, smul_eq_mul,
    ← Finset.card_filter] at h
  unfold D₃ n₄
  omega

/-- deleting an independent set `X` of degree-4 vertices and applying Theorem 1 -/
theorem eighteen_of_indep4 {X : Finset ℕ} (hX : X ⊆ H.V.filter fun v => H.deg v = 4)
    (hind : H.Indep X) : 18 * H.τ + X.card ≤ 3 * H.V.card + 4 * H.E.card := by
  have hXV : X ⊆ H.V := hX.trans (Finset.filter_subset _ _)
  have h1 := H.τ_le_delSet hXV
  have h2 := H.card_delSet_E hind
  have h3 := theorem1 (H.delSet X)
  have h4 : ∑ x ∈ X, H.deg x = 4 * X.card := by
    rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 (hX hx)).2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have h5 : (H.delSet X).V.card + X.card = H.V.card := Finset.card_sdiff_add_card_eq_card hXV
  omega

theorem henningYeo_of_indep4 (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) {X : Finset ℕ}
    (hX : X ⊆ H.V.filter fun v => H.deg v = 4) (hind : H.Indep X)
    (ht : 5 * (H.n₄ - H.D₃) ≤ 22 * X.card) : 44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card := by
  have h1 := eighteen_of_indep4 hX hind
  have h2 := five_mul_card_E_add_D₃ h4
  omega

/-- **Target 19 (1)**, as stated (maximality of `X` is not needed for the proof) -/
theorem target19_one (hΔ : H.maxDeg ≤ 4) (X : Finset ℕ)
    (hX : X ⊆ H.V.filter fun v => H.deg v = 4) (hind : H.Indep X)
    (_hmax : ∀ v ∈ H.V.filter (fun v => H.deg v = 4), v ∉ X → ¬ H.Indep (insert v X))
    (ht : 5 * (H.n₄ - H.D₃) ≤ 22 * X.card) : 44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card :=
  henningYeo_of_indep4 (fun _ hv => (Finset.le_sup hv).trans hΔ) hX hind ht

theorem deg_delV_le (v w : ℕ) : (H.delV v).deg w ≤ H.deg w :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- induction by deleting vertices of degree at least 5, for any bound `a τ ≤ b n + c m` with
`a ≤ b + 5 c` and any class closed under vertex deletion -/
theorem induct_delV (a b c : ℕ) (habc : a ≤ b + 5 * c) (P : Hypergraph → Prop)
    (hP : ∀ (G : Hypergraph) (v : ℕ), v ∈ G.V → P G → P (G.delV v))
    (base : ∀ G : Hypergraph, P G → (∀ v ∈ G.V, G.deg v ≤ 4) →
      a * G.τ ≤ b * G.V.card + c * G.E.card)
    (H : Hypergraph) (h : P H) : a * H.τ ≤ b * H.V.card + c * H.E.card := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hn
    by_cases h5 : ∃ v ∈ H.V, 5 ≤ H.deg v
    · obtain ⟨v, hv, hd⟩ := h5
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have h1 := ih _ (by omega) _ (hP H v hv h) rfl
      have h2 := H.τ_le_delV hv
      have h3 := H.card_delV_E v
      have h4 : c * 5 ≤ c * H.deg v := Nat.mul_le_mul_left c hd
      have h6 : a * H.τ ≤ a * (H.delV v).τ + a := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left a h2
      rw [← hV, ← h3, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    · push Not at h5
      exact base H h fun v hv => Nat.le_of_lt_succ (h5 v hv)

/-- no edge contains two vertices of degree at least 4 -/
def NoTwoBig (H : Hypergraph) : Prop :=
  ∀ e ∈ H.E, ∀ x ∈ e, ∀ y ∈ e, 4 ≤ H.deg x → 4 ≤ H.deg y → x = y

open Classical in
/-- every vertex of degree at least 4 shares an edge with at most 3 others of degree at least 4 -/
def FewBig (H : Hypergraph) : Prop :=
  ∀ v ∈ H.V, 4 ≤ H.deg v → (H.V.filter fun w => w ≠ v ∧ 4 ≤ H.deg w ∧ H.Linked v w).card ≤ 3

/-- **Target 19 (2)**, first class -/
theorem henningYeo_noTwoBig (H : Hypergraph) (h : H.NoTwoBig) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card := by
  refine induct_delV 44 9 7 (by omega) NoTwoBig (fun G v _ hG => ?_) (fun G hG h4 => ?_) H h
  · intro e he x hx y hy hdx hdy
    exact hG e (Finset.mem_filter.1 he).1 x hx y hy (hdx.trans (deg_delV_le v x))
      (hdy.trans (deg_delV_le v y))
  · refine henningYeo_of_indep4 (X := G.V.filter fun v => G.deg v = 4) h4 subset_rfl ?_ ?_
    · intro x hx y hy e he hxe hye
      exact hG e he x hxe y hye (Finset.mem_filter.1 hx).2.ge (Finset.mem_filter.1 hy).2.ge
    · change 5 * (G.n₄ - G.D₃) ≤ 22 * G.n₄
      omega

open Classical in
/-- **Target 19 (2)**, second class -/
theorem henningYeo_fewBig (H : Hypergraph) (h : H.FewBig) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card := by
  refine induct_delV 44 9 7 (by omega) FewBig (fun G v _ hG => ?_) (fun G hG h4 => ?_) H h
  · intro w hw hd
    refine le_trans (Finset.card_le_card ?_)
      (hG w (Finset.mem_of_mem_erase hw) (hd.trans (deg_delV_le v w)))
    intro u hu
    obtain ⟨huV, hne, hdu, e, he, hwe, hue⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase huV, hne, hdu.trans (deg_delV_le v u),
      e, (Finset.mem_filter.1 he).1, hwe, hue⟩
  · set D := G.V.filter (fun v => G.deg v = 4) with hD
    obtain ⟨X, hX, hXmax⟩ := Finset.exists_max_image (D.powerset.filter fun X => G.Indep X)
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun x hx => by simp at hx⟩⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hX
    obtain ⟨hXD, hind⟩ := hX
    have hcover : D ⊆ X.biUnion fun x =>
        insert x (G.V.filter fun w => w ≠ x ∧ 4 ≤ G.deg w ∧ G.Linked x w) := by
      intro w hw
      rw [Finset.mem_biUnion]
      by_contra hcon
      push Not at hcon
      have hwX : w ∉ X := fun hwX => hcon w hwX (Finset.mem_insert_self _ _)
      have hw' := Finset.mem_filter.1 hw
      have hnl : ∀ x ∈ X, ∀ e ∈ G.E, x ∈ e → w ∈ e → False := by
        intro x hx e he hxe hwe
        refine hcon x hx (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw'.1, ?_, hw'.2.ge,
          e, he, hxe, hwe⟩))
        rintro rfl; exact hwX hx
      have hins : G.Indep (insert w X) := by
        intro a ha b hb e he hae hbe
        rcases Finset.mem_insert.1 ha with haw | ha <;> rcases Finset.mem_insert.1 hb with hbw | hb
        · rw [haw, hbw]
        · exact (hnl b hb e he hbe (haw ▸ hae)).elim
        · exact (hnl a ha e he hae (hbw ▸ hbe)).elim
        · exact hind a ha b hb e he hae hbe
      have := hXmax (insert w X) (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hw hXD), hins⟩)
      rw [Finset.card_insert_of_notMem hwX] at this
      omega
    have hcard : G.n₄ ≤ X.card * 4 := by
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ fun x hx => ?_)
      have hx' := Finset.mem_filter.1 (hXD hx)
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hG x hx'.1 hx'.2.ge))
    exact henningYeo_of_indep4 h4 hXD hind (by omega)

/-- **Target 19 (3)** -/
theorem eightyFive (H : Hypergraph) : 85 * H.τ ≤ 18 * H.V.card + 14 * H.E.card := by
  refine induct_delV 85 18 14 (by omega) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun G _ h4 => ?_) H trivial
  have hP := G.isPartition_comps
  have key : ∀ C ∈ G.comps, 85 * (G.restrict C).τ ≤ 18 * C.card + 14 * (G.restrict C).E.card := by
    intro C hC
    by_cases hE : (G.restrict C).E = ∅
    · rw [τ_of_E_empty hE]; omega
    have h1 := theorem2 _ (connected_restrict hC)
    have hVC : (G.restrict C).V.card = C.card := by
      congr 1
    have hdeg : ∀ v ∈ (G.restrict C).V, (G.restrict C).deg v ≤ 4 := by
      intro v hv
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        (h4 v (hP.part_subset hC hv))
    have h2 : 5 * (G.restrict C).E.card ≤ 4 * (G.restrict C).V.card := by
      rw [← (G.restrict C).sum_deg, mul_comm, ← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ 4 hdeg
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hE
    have h3 : 5 ≤ (G.restrict C).V.card := by
      rw [← (G.restrict C).uniform e he]
      exact Finset.card_le_card ((G.restrict C).subset e he)
    omega
  calc 85 * G.τ = ∑ C ∈ G.comps, 85 * (G.restrict C).τ := by rw [← Finset.mul_sum, hP.sum_τ]
    _ ≤ ∑ C ∈ G.comps, (18 * C.card + 14 * (G.restrict C).E.card) := Finset.sum_le_sum key
    _ = 18 * G.V.card + 14 * G.E.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP.sum_card_V,
          hP.sum_card_E]

end Hypergraph
