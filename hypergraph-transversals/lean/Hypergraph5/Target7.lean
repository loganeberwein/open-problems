import Hypergraph5.Theorems
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp

/-!
# Target 7: the linking lemma
`link G w M k` consists of `4k + 1` disjoint copies of `G` (copy `c` shifted by `M * c`) and,
for `i < k`, the linking edge through the copies of `w` in copies `4i, …, 4i + 4`.
-/

namespace Hypergraph

variable (G : Hypergraph) (w M k : ℕ)

/-- the shift putting a vertex into copy `c` -/
def shift (M c x : ℕ) : ℕ := M * c + x

theorem shift_injective (M c : ℕ) : Function.Injective (shift M c) := fun _ _ h =>
  Nat.add_left_cancel h

def copyV (c : ℕ) : Finset ℕ := G.V.image (shift M c)

def copyE (c : ℕ) : Finset (Finset ℕ) := G.E.image (fun e => e.image (shift M c))

def linkEdge (i : ℕ) : Finset ℕ := (Finset.range 5).image (fun j => shift M (4 * i + j) w)

variable {G w M k}

theorem mem_copyV_iff {c x : ℕ} : x ∈ G.copyV M c ↔ ∃ y ∈ G.V, shift M c y = x :=
  Finset.mem_image

theorem div_of_mem_copyV (hM : ∀ x ∈ G.V, x < M) {c x : ℕ} (h : x ∈ G.copyV M c) :
    x / M = c := by
  obtain ⟨y, hy, rfl⟩ := mem_copyV_iff.1 h
  have hy' := hM y hy
  have hM0 : 0 < M := by omega
  unfold shift
  rw [Nat.mul_add_div hM0, Nat.div_eq_of_lt hy', add_zero]

theorem copyV_disjoint (hM : ∀ x ∈ G.V, x < M) {c d : ℕ} (h : c ≠ d) :
    Disjoint (G.copyV M c) (G.copyV M d) :=
  Finset.disjoint_left.2 fun _ hc hd =>
    h ((div_of_mem_copyV hM hc).symm.trans (div_of_mem_copyV hM hd))

theorem card_linkEdge (hM : ∀ x ∈ G.V, x < M) (hw : w ∈ G.V) (i : ℕ) :
    (linkEdge w M i).card = 5 := by
  have hM0 : 0 < M := by have := hM w hw; omega
  unfold linkEdge
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  unfold shift at h
  have := Nat.eq_of_mul_eq_mul_left hM0 (Nat.add_right_cancel h)
  omega

variable (G w M k) in
/-- the linked hypergraph -/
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

variable (hw : w ∈ G.V) (hM : ∀ x ∈ G.V, x < M)

theorem copy_edge_mem {c : ℕ} (hc : c < 4 * k + 1) {e : Finset ℕ} (he : e ∈ G.E) :
    e.image (shift M c) ∈ (link G w M k hw hM).E :=
  Finset.mem_union_left _ (Finset.mem_biUnion.2
    ⟨c, Finset.mem_range.2 hc, Finset.mem_image_of_mem _ he⟩)

theorem linkEdge_mem {i : ℕ} (hi : i < k) : linkEdge w M i ∈ (link G w M k hw hM).E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi))

theorem link_card_V : (link G w M k hw hM).V.card = (4 * k + 1) * G.V.card := by
  show ((Finset.range (4 * k + 1)).biUnion (G.copyV M)).card = _
  rw [Finset.card_biUnion fun c _ d _ h => copyV_disjoint hM h]
  simp only [copyV, Finset.card_image_of_injective _ (shift_injective M _), Finset.sum_const,
    Finset.card_range, smul_eq_mul]

theorem link_card_E : (link G w M k hw hM).E.card = (4 * k + 1) * G.E.card + k := by
  have hsub : ∀ c, ∀ e ∈ G.copyE M c, e ⊆ G.copyV M c ∧ e.Nonempty := by
    intro c e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact ⟨Finset.image_subset_image (G.subset f hf), (G.edge_nonempty hf).image _⟩
  have hd : (Finset.range (4 * k + 1) : Set ℕ).PairwiseDisjoint (G.copyE M) := by
    intro c _ d _ h
    refine Finset.disjoint_left.2 fun e hc hd => ?_
    obtain ⟨x, hx⟩ := (hsub c e hc).2
    exact Finset.disjoint_left.1 (copyV_disjoint hM h) ((hsub c e hc).1 hx) ((hsub d e hd).1 hx)
  have hcopy : ∀ c, (G.copyE M c).card = G.E.card := fun c =>
    Finset.card_image_of_injective _ (Finset.image_injective (shift_injective M c))
  have hmem : ∀ i j, j < 5 → shift M (4 * i + j) w ∈ linkEdge w M i := fun i j hj =>
    Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)
  have hcopyw : ∀ c, shift M c w ∈ G.copyV M c := fun c => Finset.mem_image_of_mem _ hw
  have hlink : ((Finset.range k).image (linkEdge w M)).card = k := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have h0 : shift M (4 * a + 0) w ∈ linkEdge w M b := h ▸ hmem a 0 (by omega)
    obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 h0
    have h1 := div_of_mem_copyV hM (hj' ▸ hcopyw (4 * b + j))
    have h2 := div_of_mem_copyV hM (hcopyw (4 * a + 0))
    have h3 : shift M (4 * a + 0) w ∈ linkEdge w M b := h0
    have h4 : shift M (4 * b + 0) w ∈ linkEdge w M a := h.symm ▸ hmem b 0 (by omega)
    obtain ⟨j', _, hj''⟩ := Finset.mem_image.1 h4
    have h5 := div_of_mem_copyV hM (hj'' ▸ hcopyw (4 * a + j'))
    have h6 := div_of_mem_copyV hM (hcopyw (4 * b + 0))
    omega
  have hdl : Disjoint ((Finset.range (4 * k + 1)).biUnion (G.copyE M))
      ((Finset.range k).image (linkEdge w M)) := by
    refine Finset.disjoint_left.2 fun e he hl => ?_
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hl
    have h0 := div_of_mem_copyV hM ((hsub c _ hc).1 (hmem i 0 (by omega)))
    have h1 := div_of_mem_copyV hM ((hsub c _ hc).1 (hmem i 1 (by omega)))
    have h0' := div_of_mem_copyV hM (hcopyw (4 * i + 0))
    have h1' := div_of_mem_copyV hM (hcopyw (4 * i + 1))
    omega
  show (_ ∪ _ : Finset (Finset ℕ)).card = _
  rw [Finset.card_union_of_disjoint hdl, Finset.card_biUnion hd, hlink]
  simp only [hcopy, Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem link_connected (hG : G.Connected) : (link G w M k hw hM).Connected := by
  set L := link G w M k hw hM with hL
  have hLV : ∀ c < 4 * k + 1, ∀ y ∈ G.V, shift M c y ∈ L.V := fun c hc y hy =>
    Finset.mem_biUnion.2 ⟨c, Finset.mem_range.2 hc, Finset.mem_image_of_mem _ hy⟩
  refine connected_iff.2 ⟨⟨_, hLV 0 (by omega) w hw⟩, fun S hS ⟨x, hx⟩ hcl => ?_⟩
  -- a closed set meeting a copy contains it
  have hcopy : ∀ c < 4 * k + 1, ∀ y ∈ G.V, shift M c y ∈ S → ∀ z ∈ G.V, shift M c z ∈ S := by
    intro c hc y hy hyS z hz
    have hT : G.Closed (G.V.filter (fun t => shift M c t ∈ S)) := by
      intro e he
      by_cases h : ∃ t ∈ e, shift M c t ∈ S
      · obtain ⟨t, hte, htS⟩ := h
        have := hcl.sub_of_mem (copy_edge_mem hw hM hc he)
          (Finset.mem_image_of_mem _ hte) htS
        exact Or.inl fun u hu => Finset.mem_filter.2
          ⟨G.subset e he hu, this (Finset.mem_image_of_mem _ hu)⟩
      · exact Or.inr (Finset.disjoint_left.2 fun t hte ht =>
          h ⟨t, hte, (Finset.mem_filter.1 ht).2⟩)
    have := (connected_iff.1 hG).2 _ (Finset.filter_subset _ _)
      ⟨y, Finset.mem_filter.2 ⟨hy, hyS⟩⟩ hT
    rw [← this] at hz
    exact (Finset.mem_filter.1 hz).2
  -- the linking edges connect the copies
  have hstep : ∀ i < k, ∀ j < 5, ∀ j' < 5, shift M (4 * i + j) w ∈ S →
      shift M (4 * i + j') w ∈ S := by
    intro i hi j hj j' hj' h
    have := hcl.sub_of_mem (linkEdge_mem hw hM hi)
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)) h
    exact this (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj'))
  have hiff : ∀ c < 4 * k + 1, (shift M c w ∈ S ↔ shift M 0 w ∈ S) := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · rfl
      set i := (c - 1) / 4 with hi
      have hik : i < k := by omega
      have h1 : 4 * i < c := by omega
      have h2 : c = 4 * i + (c - 4 * i) := by omega
      have h3 : c - 4 * i < 5 := by omega
      rw [← ih (4 * i) h1 (by omega), h2]
      exact ⟨fun h => by simpa using hstep i hik _ h3 0 (by omega) h,
        fun h => hstep i hik 0 (by omega) _ h3 (by simpa using h)⟩
  obtain ⟨c₀, hc₀, hx'⟩ := Finset.mem_biUnion.1 (hS hx)
  rw [Finset.mem_range] at hc₀
  obtain ⟨y, hy, rfl⟩ := mem_copyV_iff.1 hx'
  have h0 : shift M 0 w ∈ S := (hiff c₀ hc₀).1 (hcopy c₀ hc₀ y hy hx w hw)
  refine Finset.Subset.antisymm hS fun v hv => ?_
  obtain ⟨c, hc, hv'⟩ := Finset.mem_biUnion.1 hv
  rw [Finset.mem_range] at hc
  obtain ⟨z, hz, rfl⟩ := mem_copyV_iff.1 hv'
  exact hcopy c hc w hw ((hiff c hc).2 h0) z hz

theorem le_τ_link : (4 * k + 1) * G.τ ≤ (link G w M k hw hM).τ := by
  refine le_τ fun T hT => ?_
  have h : ∀ c < 4 * k + 1, G.τ ≤ (T ∩ G.copyV M c).card := by
    intro c hc
    have htr : G.IsTransversal (G.V.filter (fun t => shift M c t ∈ T)) := by
      refine ⟨Finset.filter_subset _ _, fun e he => ?_⟩
      obtain ⟨x, hx⟩ := hT.2 _ (copy_edge_mem hw hM hc he)
      rw [Finset.mem_inter, Finset.mem_image] at hx
      obtain ⟨⟨t, hte, rfl⟩, htT⟩ := hx
      exact ⟨t, Finset.mem_inter.2 ⟨hte, Finset.mem_filter.2 ⟨G.subset e he hte, htT⟩⟩⟩
    refine (τ_le htr).trans ?_
    refine Finset.card_le_card_of_injOn (shift M c) (fun t ht => ?_)
      (fun _ _ _ _ h => shift_injective M c h)
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    exact Finset.mem_inter.2 ⟨ht.2, Finset.mem_image_of_mem _ ht.1⟩
  have hd : (Finset.range (4 * k + 1) : Set ℕ).PairwiseDisjoint (fun c => T ∩ G.copyV M c) :=
    fun c _ d _ hne => (copyV_disjoint hM hne).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have h1 := Finset.sum_le_sum fun c (hc : c ∈ Finset.range (4 * k + 1)) =>
    h c (Finset.mem_range.1 hc)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.card_biUnion hd] at h1
  exact h1.trans (Finset.card_le_card
    (Finset.biUnion_subset.2 fun _ _ => Finset.inter_subset_left))

/-- if `w` lies in a minimum transversal of `G`, the linked hypergraph has `τ = (4k+1) τ(G)` -/
theorem τ_link_eq (hmin : ∃ T, G.MinT T ∧ w ∈ T) :
    (link G w M k hw hM).τ = (4 * k + 1) * G.τ := by
  refine le_antisymm ?_ (le_τ_link hw hM)
  obtain ⟨T₀, hT₀, hwT⟩ := hmin
  have htr : (link G w M k hw hM).IsTransversal
      ((Finset.range (4 * k + 1)).biUnion (fun c => T₀.image (shift M c))) := by
    constructor
    · intro x hx
      obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 hx
      exact Finset.mem_biUnion.2 ⟨c, hc, Finset.image_subset_image hT₀.1.1 h⟩
    · intro e he
      rcases Finset.mem_union.1 he with h | h
      · obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        obtain ⟨x, hx⟩ := hT₀.1.2 f hf
        rw [Finset.mem_inter] at hx
        exact ⟨shift M c x, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ hx.1,
          Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ hx.2⟩⟩⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        rw [Finset.mem_range] at hi
        exact ⟨shift M (4 * i + 4) w, Finset.mem_inter.2
          ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)),
            Finset.mem_biUnion.2 ⟨4 * i + 4, Finset.mem_range.2 (by omega),
              Finset.mem_image_of_mem _ hwT⟩⟩⟩
  refine (τ_le htr).trans (Finset.card_biUnion_le.trans ?_)
  have : ∀ c ∈ Finset.range (4 * k + 1), (T₀.image (shift M c)).card ≤ G.τ := fun c _ =>
    Finset.card_image_le.trans (le_of_eq hT₀.2)
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem link_n_add_m : (link G w M k hw hM).V.card + (link G w M k hw hM).E.card
    = (4 * k + 1) * (G.V.card + G.E.card) + k := by
  rw [link_card_V, link_card_E]; ring

/-- every connected `G` admits the data `w`, `M` needed to link its copies -/
theorem exists_link_data (hG : G.Connected) : ∃ w M, w ∈ G.V ∧ ∀ x ∈ G.V, x < M := by
  obtain ⟨w, hw⟩ := (connected_iff.1 hG).1
  exact ⟨w, G.V.sup id + 1, hw, fun x hx => Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩

/-- **Linking lemma.** -/
theorem linking_lemma (G : Hypergraph) (hG : G.Connected) (k : ℕ) :
    ∃ L : Hypergraph, L.Connected ∧ (4 * k + 1) * G.τ ≤ L.τ ∧
      L.V.card + L.E.card = (4 * k + 1) * (G.V.card + G.E.card) + k := by
  obtain ⟨w, M, hw, hM⟩ := exists_link_data hG
  exact ⟨link G w M k hw hM, link_connected hw hM hG, le_τ_link hw hM, link_n_add_m hw hM⟩

/-- if `16 τ(G) ≥ 3 s(G) + 1` then linked copies violate `65 τ ≤ 12 (n + m) + 3` -/
theorem linking_violates (hG : G.Connected) (h : 3 * (G.V.card + G.E.card) + 1 ≤ 16 * G.τ)
    (k : ℕ) : ∃ L : Hypergraph, L.Connected ∧ 12 * (L.V.card + L.E.card) + 3 < 65 * L.τ := by
  obtain ⟨L, hc, hτ, hs⟩ := linking_lemma G hG k
  refine ⟨L, hc, ?_⟩
  have h1 := Nat.mul_le_mul_left (4 * k + 1) h
  have h2 : (4 * k + 1) * (3 * (G.V.card + G.E.card) + 1)
      = 3 * ((4 * k + 1) * (G.V.card + G.E.card)) + (4 * k + 1) := by ring
  have h3 : (4 * k + 1) * (16 * G.τ) = 16 * ((4 * k + 1) * G.τ) := by ring
  have h4 : (4 * k + 1) * (G.V.card + G.E.card)
      = 4 * (k * (G.V.card + G.E.card)) + (G.V.card + G.E.card) := by ring
  omega

/-- if `q(5) = 12/65` holds with the additive constant `3`, then `16 τ ≤ 3 (n + m)` -/
theorem q_requires_sixteen
    (h : ∀ H : Hypergraph, H.Connected → 65 * H.τ ≤ 12 * (H.V.card + H.E.card) + 3) :
    ∀ G : Hypergraph, G.Connected → 16 * G.τ ≤ 3 * (G.V.card + G.E.card) := by
  intro G hG
  by_contra hne
  obtain ⟨L, hL, hlt⟩ := linking_violates hG (by omega) 0
  exact absurd (h L hL) (not_le.2 hlt)

/-- asymptotic form: a `G` violating `16 τ ≤ 3 (n + m)` forces `τ > 12/65 (n + m) + C` -/
theorem linking_asymptotic (hG : G.Connected) (h : 3 * (G.V.card + G.E.card) + 1 ≤ 16 * G.τ)
    (C : ℚ) : ∃ L : Hypergraph, L.Connected ∧
      12 / 65 * ((L.V.card : ℚ) + L.E.card) + C < L.τ := by
  set s := G.V.card + G.E.card with hs
  set t := G.τ with ht
  have hcoef : (0 : ℚ) < 4 * t - 12 / 65 * (4 * s + 1) := by
    have h' : (3 : ℚ) * s + 1 ≤ 16 * t := by exact_mod_cast h
    have : (0 : ℚ) ≤ s := Nat.cast_nonneg s
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - (t - 12 / 65 * s)) / (4 * t - 12 / 65 * (4 * s + 1)))
  rw [div_lt_iff₀ hcoef] at hk
  obtain ⟨L, hc, hτ, hsz⟩ := linking_lemma G hG k
  refine ⟨L, hc, ?_⟩
  have h1 : ((4 * k + 1) * t : ℚ) ≤ L.τ := by exact_mod_cast hτ
  have h2 : (L.V.card : ℚ) + L.E.card = (4 * k + 1) * s + k := by
    exact_mod_cast hsz
  rw [h2]
  linarith

theorem q_requires_sixteen_asymptotic
    (h : ∃ C : ℚ, ∀ H : Hypergraph, H.Connected →
      (H.τ : ℚ) ≤ 12 / 65 * ((H.V.card : ℚ) + H.E.card) + C) :
    ∀ G : Hypergraph, G.Connected → 16 * G.τ ≤ 3 * (G.V.card + G.E.card) := by
  obtain ⟨C, h⟩ := h
  intro G hG
  by_contra hne
  obtain ⟨L, hL, hlt⟩ := linking_asymptotic hG (by omega) C
  exact absurd (h L hL) (not_le.2 hlt)

end Hypergraph
