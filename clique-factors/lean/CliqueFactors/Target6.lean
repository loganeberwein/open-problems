import CliqueFactors.Target5
import CliqueFactors.Sharp

/-!
# Target 6: sharpness at every index, `K_{m+1,m,m,m−1}`, and the family `T ∨ H`
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- If `k` vertices have degree `δ` and all others degree at least `Δ > δ`, then in every
non-decreasing listing the first `k` degrees are `δ` and the others are at least `Δ`. -/
theorem two_level (f : V → ℕ) (L : Finset V) (δ Δ : ℕ) (hδ : δ < Δ) (hL : ∀ v ∈ L, f v = δ)
    (hO : ∀ v ∉ L, Δ ≤ f v) {n : ℕ} (e : Fin n ≃ V) (he : Monotone fun i => f (e i))
    (i : Fin n) : (i.val < L.card → f (e i) = δ) ∧ (L.card ≤ i.val → Δ ≤ f (e i)) := by
  constructor
  · intro hi
    by_cases hm : e i ∈ L
    · exact hL _ hm
    have h1 := hO _ hm
    have : L ⊆ (Iio i).image e := by
      intro v hv
      refine mem_image.2 ⟨e.symm v, mem_Iio.2 ?_, e.apply_symm_apply v⟩
      by_contra hij
      have h2 : f (e i) ≤ f (e (e.symm v)) := he (not_lt.1 hij)
      rw [e.apply_symm_apply, hL v hv] at h2
      omega
    have := (card_le_card this).trans card_image_le
    rw [Fin.card_Iio] at this
    omega
  · intro hi
    by_cases hm : e i ∈ L
    swap
    · exact hO _ hm
    have : (Iic i).image e ⊆ L := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
      by_contra hv'
      have h1 := hO _ hv'
      have h2 : f (e j) ≤ f (e i) := he (mem_Iic.1 hj)
      rw [hL _ hm] at h2
      omega
    have := card_le_card this
    rw [card_image_of_injective _ e.injective, Fin.card_Iic] at this
    omega

/-- an independent set larger than `m` rules out a `K₄`-factor on `4m` vertices -/
theorem no_factor_of_indep (G : SimpleGraph V) (m : ℕ) (hn : Fintype.card V = 4 * m)
    (I : Finset V) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (hm : m < I.card) :
    ¬ HasCliqueFactor G 4 := by
  rintro ⟨P, hP, hd, hU⟩
  have hcard : P.card = m := by
    have h1 : (P.biUnion id).card = ∑ s ∈ P, s.card := card_biUnion hd
    have h2 : ∑ s ∈ P, s.card = P.card * 4 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun s hs => (hP s hs).card_eq
    rw [hU, card_univ, hn, h2] at h1
    omega
  have cover : ∀ v : V, ∃ s ∈ P, v ∈ s := fun v => by
    have : v ∈ P.biUnion id := by rw [hU]; exact mem_univ v
    exact mem_biUnion.1 this
  choose part hpart hmem using cover
  have : I.card ≤ P.card := by
    refine card_le_card_of_injOn part (fun v _ => hpart v) fun a ha b hb e => ?_
    by_contra hab
    exact hI a ha b hb ((hP _ (hpart a)).isClique (hmem a) (e ▸ hmem b) hab)
  omega

/-! ## Graphs on parts -/

section Parts

variable {p : ℕ} (size : Fin p → ℕ) (J : Fin p → Fin p → Prop) (hJ : ∀ a b, J a b → J b a)

/-- vertices in part `q` and part `q'` are adjacent iff `J q q'` -/
def partGraph : SimpleGraph (Σ q : Fin p, Fin (size q)) where
  Adj u v := u ≠ v ∧ J u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, hJ _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem partGraph_degree (v : Σ q : Fin p, Fin (size q)) :
    (partGraph size J hJ).degree v + (if J v.1 v.1 then 1 else 0)
      = ∑ q, if J v.1 q then size q else 0 := by
  have h1 : (univ.filter fun u : Σ q, Fin (size q) => J v.1 u.1).card
      = ∑ q, if J v.1 q then size q else 0 := by
    rw [card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [*]
  have h2 : (partGraph size J hJ).neighborFinset v
      = (univ.filter fun u : Σ q, Fin (size q) => J v.1 u.1).erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, mem_erase, mem_filter]
    exact ⟨fun h => ⟨h.1.symm, mem_univ _, h.2⟩, fun h => ⟨h.1.symm, h.2.2⟩⟩
  rw [← (partGraph size J hJ).card_neighborFinset_eq_degree, h2, ← h1]
  by_cases h : J v.1 v.1
  · have hv : v ∈ univ.filter (fun u : Σ q, Fin (size q) => J v.1 u.1) :=
      mem_filter.2 ⟨mem_univ _, h⟩
    rw [if_pos h, card_erase_add_one hv]
  · have hv : v ∉ univ.filter (fun u : Σ q, Fin (size q) => J v.1 u.1) := fun hv =>
      h (mem_filter.1 hv).2
    rw [if_neg h, add_zero, erase_eq_of_notMem hv]

/-- the vertices of part `q` -/
noncomputable def part (q : Fin p) : Finset (Σ q : Fin p, Fin (size q)) :=
  univ.filter fun v => v.1 = q

theorem mem_part {q : Fin p} {v : Σ q : Fin p, Fin (size q)} : v ∈ part size q ↔ v.1 = q := by
  simp [part]

theorem card_part (q : Fin p) : (part size q).card = size q := by
  have : part size q = univ.image fun i : Fin (size q) => (⟨q, i⟩ : Σ q, Fin (size q)) := by
    ext ⟨a, i⟩
    rw [mem_part]
    constructor
    · rintro rfl; exact mem_image.2 ⟨i, mem_univ _, rfl⟩
    · intro h
      obtain ⟨j, _, h⟩ := mem_image.1 h
      exact (congrArg Sigma.fst h).symm
  rw [this, card_image_of_injective _ sigma_mk_injective, card_univ, Fintype.card_fin]

end Parts

/-! ## The construction at index `k`: parts `A, B, C₁, C₂, C₀` -/

/-- sizes `k, 2m − 2k + 1, m, m, k − 1` -/
def bsize (m k : ℕ) : Fin 5 → ℕ := ![k, 2 * m - 2 * k + 1, m, m, k - 1]

/-- `B` and `C₀` are cliques; distinct parts are joined except `A`–`B` -/
def bjoined (a b : Fin 5) : Prop := if a = b then a = 1 ∨ a = 4 else a.val + b.val ≠ 1

instance : DecidableRel bjoined := fun a b => by unfold bjoined; infer_instance

theorem bjoined_symm (a b : Fin 5) : bjoined a b → bjoined b a := by revert a b; decide

abbrev BV (m k : ℕ) := Σ q : Fin 5, Fin (bsize m k q)

def bGraph (m k : ℕ) : SimpleGraph (BV m k) := partGraph (bsize m k) bjoined bjoined_symm

theorem card_BV (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) : Fintype.card (BV m k) = 4 * m := by
  rw [Fintype.card_sigma]
  simp only [Fin.sum_univ_five, Fintype.card_fin]
  simp [bsize]
  omega

theorem bGraph_degrees (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) (v : BV m k) :
    (v.1 = 0 → (bGraph m k).degree v = 2 * m + k - 1) ∧
    (v.1 ≠ 0 → 3 * m ≤ (bGraph m k).degree v) := by
  have h := partGraph_degree (bsize m k) bjoined bjoined_symm v
  change (bGraph m k).degree v + _ = _ at h
  obtain ⟨q, i⟩ := v
  fin_cases q <;> simp [Fin.sum_univ_five, bjoined, bsize] at h ⊢ <;> omega

theorem bGraph_no_factor (m k : ℕ) (hk : 1 ≤ k) : ¬ HasCliqueFactor (bGraph m k) 4 := by
  letI : DecidableEq (BV m k) := Classical.decEq _
  rintro ⟨P, hP, hd, hU⟩
  have cover : ∀ v : BV m k, ∃ s ∈ P, v ∈ s := fun v => by
    have h := mem_univ v
    rw [← hU] at h
    exact mem_biUnion.1 h
  choose pt hpt hmem using cover
  -- every clique through a vertex of `A` contains a vertex of `C₀`
  have key : ∀ a ∈ part (bsize m k) 0, ∃ c ∈ part (bsize m k) 4, c ∈ pt a := by
    intro a ha
    rw [mem_part] at ha
    by_contra h
    have hcl := hP _ (hpt a)
    have h3 : ((pt a).erase a).card = 3 := by
      rw [card_erase_of_mem (hmem a), hcl.card_eq]
    have h2 : ((pt a).erase a).card ≤ ({2, 3} : Finset (Fin 5)).card := by
      refine card_le_card_of_injOn Sigma.fst (fun u hu => ?_) fun u hu w hw e => ?_
      · obtain ⟨hua, hus⟩ := mem_erase.1 (mem_coe.1 hu)
        have hj : bjoined 0 u.1 := ha ▸ (hcl.isClique (hmem a) hus hua.symm).2
        have h4 : u.1 ≠ 4 := fun e => h ⟨u, (mem_part _).2 e, hus⟩
        have : ∀ q : Fin 5, bjoined 0 q → q ≠ 4 → q ∈ ({2, 3} : Finset (Fin 5)) := by decide
        exact mem_coe.2 (this _ hj h4)
      · obtain ⟨hua, hus⟩ := mem_erase.1 (mem_coe.1 hu)
        obtain ⟨_, hws⟩ := mem_erase.1 (mem_coe.1 hw)
        by_contra hne
        have hj : bjoined u.1 w.1 := (hcl.isClique hus hws hne).2
        rw [← e] at hj
        have h1 : u.1 = 1 ∨ u.1 = 4 := by simpa [bjoined] using hj
        have h0 : bjoined 0 u.1 := ha ▸ (hcl.isClique (hmem a) hus hua.symm).2
        rcases h1 with h1 | h1
        · rw [h1] at h0; exact absurd h0 (by decide)
        · exact h ⟨u, (mem_part _).2 h1, hus⟩
    have : ({2, 3} : Finset (Fin 5)).card = 2 := by decide
    omega
  choose f hf hfm using key
  have inj : (part (bsize m k) 0).card ≤ (part (bsize m k) 4).card := by
    refine card_le_card_of_injOn (fun a => if ha : a ∈ part (bsize m k) 0 then f a ha else a)
      (fun a ha => ?_) fun a ha b hb e => ?_
    · have ha' : a ∈ part (bsize m k) 0 := mem_coe.1 ha
      simp only [dif_pos ha']
      exact mem_coe.2 (hf a ha')
    · have ha' : a ∈ part (bsize m k) 0 := mem_coe.1 ha
      have hb' : b ∈ part (bsize m k) 0 := mem_coe.1 hb
      simp only [dif_pos ha', dif_pos hb'] at e
      have same : pt a = pt b := by
        by_contra hne
        exact disjoint_left.1 (hd (mem_coe.2 (hpt a)) (mem_coe.2 (hpt b)) hne) (hfm a ha')
          (e ▸ hfm b hb')
      by_contra hab
      have hj : bjoined a.1 b.1 :=
        ((hP _ (hpt a)).isClique (hmem a) (same ▸ hmem b) hab).2
      rw [(mem_part _).1 ha', (mem_part _).1 hb'] at hj
      exact absurd hj (by decide)
  rw [card_part, card_part] at inj
  simp [bsize] at inj
  omega

/-- **Target 6**, first family.  In every non-decreasing listing `d_i = 2m + k − 1` for `i ≤ k`
and `d_i ≥ 3m` for `i > k`; hence every BKT bound holds except the one at index `k`, which fails by
exactly one; and there is no `K₄`-factor. -/
theorem sharpness_index (m k : ℕ) (hk : 1 ≤ k) (hkm : k < m) :
    Fintype.card (BV m k) = 4 * m ∧ ¬ HasCliqueFactor (bGraph m k) 4 ∧
    (∃ e : Fin (4 * m) ≃ BV m k, Monotone fun i => (bGraph m k).degree (e i)) ∧
    ∀ e : Fin (4 * m) ≃ BV m k, (Monotone fun i => (bGraph m k).degree (e i)) →
      (∀ i : Fin (4 * m), i.val + 1 = k → (bGraph m k).degree (e i) + 1 = 2 * m + k) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m → i.val + 1 ≠ k →
        2 * m + (i.val + 1) ≤ (bGraph m k).degree (e i)) ∧
      (∀ i : Fin (4 * m), i.val = m → 3 * m ≤ (bGraph m k).degree (e i)) := by
  have hn := card_BV m k hk hkm
  refine ⟨hn, bGraph_no_factor m k hk, exists_sorted (fun v => (bGraph m k).degree v) _ hn, fun e he => ?_⟩
  have hL : (part (bsize m k) 0).card = k := by rw [card_part]; rfl
  have two := two_level (fun v => (bGraph m k).degree v) (part (bsize m k) 0) (2 * m + k - 1)
    (3 * m) (by omega) (fun v hv => (bGraph_degrees m k hk hkm v).1 ((mem_part _).1 hv))
    (fun v hv => (bGraph_degrees m k hk hkm v).2 fun h => hv ((mem_part _).2 h)) e he
  rw [hL] at two
  refine ⟨fun i hi => ?_, fun i hi hik => ?_, fun i hi => ?_⟩
  · have := (two i).1 (by omega); omega
  · rcases lt_or_ge i.val k with h | h
    · have := (two i).1 h; omega
    · have := (two i).2 h; omega
  · have := (two i).2 (by omega); omega

/-! ## The family `T ∨ H` -/

/-- **Target 6**, third family.  `T` is independent of size `m+1` and joined to everything else,
and the complement of `H = G − T` has maximum degree at most `m − 1`. -/
theorem sharpness_join (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : 1 ≤ m)
    (hn : Fintype.card V = 4 * m) (T : Finset V) (hT : T.card = m + 1)
    (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) (hjoin : ∀ t ∈ T, ∀ v ∉ T, G.Adj t v)
    (hH : ∀ v ∉ T, ((univ \ T).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card ≤ m - 1) :
    ¬ HasCliqueFactor G 4 ∧
    ∀ e : Fin (4 * m) ≃ V, (Monotone fun i => G.degree (e i)) →
      (∀ i : Fin (4 * m), i.val = m → G.degree (e i) + 1 = 3 * m) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m → 2 * m + (i.val + 1) ≤ G.degree (e i)) := by
  refine ⟨no_factor_of_indep G m hn T hind (by omega), fun e he => ?_⟩
  have hrest : (univ \ T).card + (m + 1) = 4 * m := by
    rw [← hT, card_sdiff_add_card_eq_card (subset_univ _), card_univ, hn]
  have degT : ∀ t ∈ T, G.degree t = 3 * m - 1 := by
    intro t ht
    have : G.neighborFinset t = univ \ T := by
      ext v
      rw [SimpleGraph.mem_neighborFinset, mem_sdiff]
      exact ⟨fun h => ⟨mem_univ _, fun hv => hind t ht v hv h⟩, fun h => hjoin t ht v h.2⟩
    rw [← G.card_neighborFinset_eq_degree, this]; omega
  have degO : ∀ v ∉ T, 3 * m ≤ G.degree v := by
    intro v hv
    have hsub : T ∪ ((univ \ T).erase v \ (univ \ T).filter fun u => u ≠ v ∧ ¬ G.Adj v u)
        ⊆ G.neighborFinset v := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_union.1 hu with hu | hu
      · exact (hjoin u hu v hv).symm
      · obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
        obtain ⟨h3, h4⟩ := mem_erase.1 h1
        by_contra h
        exact h2 (mem_filter.2 ⟨h4, h3, h⟩)
    have hd : Disjoint T ((univ \ T).erase v \ (univ \ T).filter fun u => u ≠ v ∧ ¬ G.Adj v u) :=
      disjoint_left.2 fun u hu h =>
        (mem_sdiff.1 (mem_of_mem_erase (mem_sdiff.1 h).1)).2 hu
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hd, G.card_neighborFinset_eq_degree] at h1
    have h2 := le_card_sdiff ((univ \ T).filter fun u => u ≠ v ∧ ¬ G.Adj v u)
      ((univ \ T).erase v)
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ _, hv⟩)] at h2
    have h3 := hH v hv
    omega
  have two := two_level (fun v => G.degree v) T (3 * m - 1) (3 * m) (by omega) degT degO e he
  rw [hT] at two
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have := (two i).1 (by omega); omega
  · have := (two i).1 (by omega); omega

/-! ## `K_{m+1,m,m,m−1}` -/

def msize (m : ℕ) : Fin 4 → ℕ := ![m + 1, m, m, m - 1]

abbrev MV (m : ℕ) := Σ q : Fin 4, Fin (msize m q)

def multiGraph (m : ℕ) : SimpleGraph (MV m) :=
  partGraph (msize m) (fun a b => a ≠ b) fun _ _ h => h.symm

/-- **Target 6**, second family: the `m+1` smallest degrees are `3m − 1`, the bounds at indices
below `m+1` hold, the one at `m+1` fails by one, and there is no `K₄`-factor. -/
theorem sharpness_multipartite (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (MV m) = 4 * m ∧ ¬ HasCliqueFactor (multiGraph m) 4 ∧
    (∃ e : Fin (4 * m) ≃ MV m, Monotone fun i => (multiGraph m).degree (e i)) ∧
    ∀ e : Fin (4 * m) ≃ MV m, (Monotone fun i => (multiGraph m).degree (e i)) →
      (∀ i : Fin (4 * m), i.val ≤ m → (multiGraph m).degree (e i) + 1 = 3 * m) ∧
      (∀ i : Fin (4 * m), i.val + 1 < m →
        2 * m + (i.val + 1) ≤ (multiGraph m).degree (e i)) := by
  have hn : Fintype.card (MV m) = 4 * m := by
    rw [Fintype.card_sigma]
    simp only [Fin.sum_univ_four, Fintype.card_fin]
    simp [msize]
    omega
  set T := part (msize m) 0 with hTd
  have hT : T.card = m + 1 := by rw [hTd, card_part]; rfl
  have hind : ∀ a ∈ T, ∀ b ∈ T, ¬ (multiGraph m).Adj a b := fun a ha b hb h =>
    h.2 (((mem_part _).1 ha).trans ((mem_part _).1 hb).symm)
  have hjoin : ∀ t ∈ T, ∀ v ∉ T, (multiGraph m).Adj t v := by
    intro t ht v hv
    have h1 := (mem_part _).1 ht
    have h2 : v.1 ≠ 0 := fun h => hv ((mem_part _).2 h)
    have h3 : t.1 ≠ v.1 := fun h => h2 (h.symm.trans h1)
    exact ⟨fun h => h3 (congrArg Sigma.fst h), h3⟩
  have hH : ∀ v ∉ T,
      ((univ \ T).filter fun u => u ≠ v ∧ ¬ (multiGraph m).Adj v u).card ≤ m - 1 := by
    intro v hv
    have h2 : v.1 ≠ 0 := fun h => hv ((mem_part _).2 h)
    have hsub : ((univ \ T).filter fun u => u ≠ v ∧ ¬ (multiGraph m).Adj v u)
        ⊆ (part (msize m) v.1).erase v := by
      intro u hu
      obtain ⟨_, h3, h4⟩ := mem_filter.1 hu
      refine mem_erase.2 ⟨h3, (mem_part _).2 ?_⟩
      by_contra h
      exact h4 ⟨fun e => h3 e.symm, fun e => h e.symm⟩
    have h1 := card_le_card hsub
    have hv' : v ∈ part (msize m) v.1 := (mem_part _).2 rfl
    rw [card_erase_of_mem hv', card_part] at h1
    have : msize m v.1 ≤ m := by
      have : ∀ q : Fin 4, q ≠ 0 → msize m q ≤ m := by
        intro q hq
        fin_cases q
        · exact absurd rfl hq
        all_goals simp [msize]
      exact this _ h2
    omega
  have J := sharpness_join (multiGraph m) m hm hn T hT hind hjoin
    (fun v hv => by convert hH v hv)
  refine ⟨hn, J.1, exists_sorted (fun v => (multiGraph m).degree v) _ hn, fun e he => ⟨fun i hi => ?_, (J.2 e he).2⟩⟩
  have hm' : m < 4 * m := by omega
  have h1 := (J.2 e he).1 ⟨m, hm'⟩ rfl
  have h2 : (multiGraph m).degree (e i) ≤ (multiGraph m).degree (e ⟨m, hm'⟩) := he hi
  have h3 : 3 * m ≤ (multiGraph m).degree (e i) + 1 := by
    have := partGraph_degree (msize m) (fun a b => a ≠ b) (fun _ _ h => h.symm) (e i)
    change (multiGraph m).degree (e i) + _ = _ at this
    generalize e i = v at this ⊢
    obtain ⟨q, j⟩ := v
    fin_cases q <;> simp [Fin.sum_univ_four, msize] at this ⊢ <;> omega
  omega

end CliqueFactors
