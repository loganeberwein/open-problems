/-
From a family of twelve sets to a model of one of the seventeen cases.
-/
import Hypergraph5.NT.Enc
import Hypergraph5.Indep4
import Mathlib.Tactic.IntervalCases

namespace NT

open Finset

/-! ### At most nineteen points -/

set_option synthInstance.maxSize 2000 in
theorem sixty_bound : ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    15 ≤ a + b + c + d → 60 / a + 60 / b + 60 / c + 60 / d ≤ 99 := by
  decide +kernel

theorem card_points (F : Finset (Finset ℕ)) (hF : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 5) :
    (F.biUnion id).card ≤ 19 := by
  set U := F.biUnion id with hU
  set d : ℕ → ℕ := fun p => (F.filter fun A => p ∈ A).card with hdef
  have hpos : ∀ A ∈ F, ∀ p ∈ A, 1 ≤ d p := fun A hA p hp =>
    card_pos.2 ⟨A, mem_filter.2 ⟨hA, hp⟩⟩
  have hsum : ∑ p ∈ U, ∑ _A ∈ F.filter (fun A => p ∈ A), 60 / d p
      = ∑ A ∈ F, ∑ p ∈ A, 60 / d p := by
    refine sum_comm' fun p A => ?_
    simp only [mem_filter, hU, mem_biUnion, id]
    constructor
    · rintro ⟨_, hA, hp⟩
      exact ⟨hp, hA⟩
    · rintro ⟨hp, hA⟩
      exact ⟨⟨A, hA, hp⟩, hA, hp⟩
  have h60 : ∑ p ∈ U, ∑ _A ∈ F.filter (fun A => p ∈ A), 60 / d p = 60 * U.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨A, hA, hpA⟩ := mem_biUnion.1 hp
    have h1 := hpos A hA p hpA
    have h5 : d p ≤ 5 := hd p
    rw [sum_const, smul_eq_mul]
    change d p * (60 / d p) = 60
    have key : ∀ n < 6, 1 ≤ n → n * (60 / n) = 60 := by decide
    exact key _ (by omega) h1
  have hA : ∀ A ∈ F, ∑ p ∈ A, 60 / d p ≤ 99 := by
    intro A hA
    have h11 : 11 ≤ ∑ p ∈ A, (d p - 1) := by
      have hsub : F.erase A ⊆ A.biUnion fun p => (F.filter fun B => p ∈ B).erase A := by
        intro B hB
        obtain ⟨hne, hBF⟩ := mem_erase.1 hB
        obtain ⟨p, hp⟩ := hi A hA B hBF
        rw [mem_inter] at hp
        exact mem_biUnion.2 ⟨p, hp.1, mem_erase.2 ⟨hne, mem_filter.2 ⟨hBF, hp.2⟩⟩⟩
      have := (card_le_card hsub).trans card_biUnion_le
      rw [card_erase_of_mem hA, hF] at this
      refine this.trans (le_of_eq (sum_congr rfl fun p hp => ?_))
      rw [card_erase_of_mem (mem_filter.2 ⟨hA, hp⟩)]
    obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := card_eq_four.1 (h4 A hA)
    have s : ∀ f : ℕ → ℕ, ∑ p ∈ ({a, b, c, e} : Finset ℕ), f p = f a + f b + f c + f e := by
      intro f
      rw [sum_insert (by simp [hab, hac, hae]), sum_insert (by simp [hbc, hbe]),
        sum_insert (by simpa using hce), sum_singleton]
      omega
    rw [s] at h11 ⊢
    have pa := hpos _ hA a (by simp)
    have pb := hpos _ hA b (by simp)
    have pc := hpos _ hA c (by simp)
    have pe := hpos _ hA e (by simp)
    have qa : d a ≤ 5 := hd a
    have qb : d b ≤ 5 := hd b
    have qc : d c ≤ 5 := hd c
    have qe : d e ≤ 5 := hd e
    exact sixty_bound _ (by omega) _ (by omega) _ (by omega) _ (by omega) pa pb pc pe (by omega)
  have := sum_le_card_nsmul F _ 99 hA
  rw [← hsum, h60, hF, smul_eq_mul] at this
  omega

/-! ### Labelling the points by the pattern of three sets -/

abbrev V3 := Bool × Bool × Bool

theorem count3 (U : Finset ℕ) (g : ℕ → V3) (P : V3 → Bool) :
    (U.filter fun p => P (g p) = true).card
      = ∑ s : V3, if P s = true then (U.filter fun p => g p = s).card else 0 := by
  rw [card_filter, ← sum_fiberwise_of_maps_to (fun p _ => mem_univ (g p))]
  refine sum_congr rfl fun s _ => ?_
  have : ∀ p ∈ U.filter (fun p => g p = s), (if P (g p) = true then 1 else 0)
      = (if P s = true then 1 else 0 : ℕ) := by
    intro p hp
    rw [(mem_filter.1 hp).2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul]
  split <;> simp

/-- equal intersection pattern (and no more points) gives an injection preserving membership -/
theorem transport (U W : Finset ℕ) (g g' : ℕ → V3) (hUW : U.card ≤ W.card)
    (h : ∀ P ∈ [fun s : V3 => s.1, fun s => s.2.1, fun s => s.2.2, fun s => s.1 && s.2.1,
        fun s => s.1 && s.2.2, fun s => s.2.1 && s.2.2, fun s => s.1 && s.2.1 && s.2.2],
      (U.filter fun p => P (g p) = true).card = (W.filter fun p => P (g' p) = true).card) :
    ∃ f : ℕ → ℕ, Set.InjOn f U ∧ ∀ p ∈ U, f p ∈ W ∧ g' (f p) = g p := by
  have hn : ∀ s : V3, (U.filter fun p => g p = s).card ≤ (W.filter fun p => g' p = s).card := by
    have e : ∀ (X : Finset ℕ) (k : ℕ → V3), X.card = ∑ s : V3, (X.filter fun p => k p = s).card :=
      fun X k => card_eq_sum_card_fiberwise (fun p _ => mem_univ (k p))
    rw [e U g, e W g'] at hUW
    have h1 := h (fun s => s.1) (by simp)
    rw [count3 U g (fun s => s.1), count3 W g' (fun s => s.1)] at h1
    have h2 := h (fun s => s.2.1) (by simp)
    rw [count3 U g (fun s => s.2.1), count3 W g' (fun s => s.2.1)] at h2
    have h3 := h (fun s => s.2.2) (by simp)
    rw [count3 U g (fun s => s.2.2), count3 W g' (fun s => s.2.2)] at h3
    have h4 := h (fun s => s.1 && s.2.1) (by simp)
    rw [count3 U g (fun s => s.1 && s.2.1), count3 W g' (fun s => s.1 && s.2.1)] at h4
    have h5 := h (fun s => s.1 && s.2.2) (by simp)
    rw [count3 U g (fun s => s.1 && s.2.2), count3 W g' (fun s => s.1 && s.2.2)] at h5
    have h6 := h (fun s => s.2.1 && s.2.2) (by simp)
    rw [count3 U g (fun s => s.2.1 && s.2.2), count3 W g' (fun s => s.2.1 && s.2.2)] at h6
    have h7 := h (fun s => s.1 && s.2.1 && s.2.2) (by simp)
    rw [count3 U g (fun s => s.1 && s.2.1 && s.2.2), count3 W g' (fun s => s.1 && s.2.1 && s.2.2)] at h7
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, if_true, if_false, add_zero, zero_add] at h1 h2 h3 h4 h5 h6 h7 hUW
    rintro ⟨x, y, z⟩
    cases x <;> cases y <;> cases z <;> omega
  have emb : ∀ s : V3, Nonempty ((U.filter fun p => g p = s) ↪ (W.filter fun p => g' p = s)) := by
    intro s
    apply Function.Embedding.nonempty_of_card_le
    simpa using hn s
  have e : ∀ s : V3, (U.filter fun p => g p = s) ↪ (W.filter fun p => g' p = s) :=
    fun s => Classical.choice (emb s)
  let f : ℕ → ℕ := fun p =>
    if hp : p ∈ U then (e (g p) ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩).1 else 0
  have hf : ∀ (s : V3) (p : ℕ) (hp : p ∈ U.filter fun p => g p = s), f p = (e s ⟨p, hp⟩).1 := by
    intro s p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    subst h2
    simp only [f, dif_pos h1]
  have hmem : ∀ p ∈ U, f p ∈ W ∧ g' (f p) = g p := by
    intro p hp
    have hp' : p ∈ U.filter fun q => g q = g p := mem_filter.2 ⟨hp, rfl⟩
    rw [hf (g p) p hp']
    exact mem_filter.1 (e (g p) ⟨p, hp'⟩).2
  refine ⟨f, fun p hp q hq hpq => ?_, hmem⟩
  have hg : g q = g p := by
    rw [← (hmem p hp).2, ← (hmem q hq).2, hpq]
  have hp' : p ∈ U.filter fun r => g r = g p := mem_filter.2 ⟨hp, rfl⟩
  have hq' : q ∈ U.filter fun r => g r = g p := mem_filter.2 ⟨hq, hg⟩
  rw [hf _ p hp', hf _ q hq'] at hpq
  have := (e (g p)).injective (Subtype.ext hpq)
  exact congrArg Subtype.val this

theorem cnt (n : ℕ) (q : ℕ → Bool) :
    (List.range n).countP q = ((range n).filter fun p => q p = true).card := by
  rw [List.countP_eq_length_filter]
  simp [Finset.filter, Finset.card, Finset.range, Multiset.range]

theorem canon_counts : ∀ j < 17,
    (List.range 19).countP (canon j 0) = 4 ∧ (List.range 19).countP (canon j 1) = 4 ∧
    (List.range 19).countP (canon j 2) = 4 ∧
    (List.range 19).countP (fun p => canon j 0 p && canon j 1 p) = (typ j).1 ∧
    (List.range 19).countP (fun p => canon j 0 p && canon j 2 p) = (typ j).2.1 ∧
    (List.range 19).countP (fun p => canon j 1 p && canon j 2 p) = (typ j).2.2.1 ∧
    (List.range 19).countP (fun p => canon j 0 p && canon j 1 p && canon j 2 p)
      = (typ j).2.2.2 := by
  decide +kernel

/-! ### Order by the binary value of the incidence matrix -/

theorem sum_two_pow_lt {S T : Finset ℕ} {a : ℕ} (haT : a ∈ T) (haS : a ∉ S)
    (h : ∀ b, a < b → (b ∈ S ↔ b ∈ T)) : ∑ k ∈ S, 2 ^ k < ∑ k ∈ T, 2 ^ k := by
  have hS := sum_filter_add_sum_filter_not S (fun k => a < k) (fun k => 2 ^ k)
  have hT := sum_filter_add_sum_filter_not T (fun k => a < k) (fun k => 2 ^ k)
  have he : S.filter (fun k => a < k) = T.filter (fun k => a < k) := by
    ext b
    simp only [mem_filter]
    constructor
    · rintro ⟨hb, hab⟩; exact ⟨(h b hab).1 hb, hab⟩
    · rintro ⟨hb, hab⟩; exact ⟨(h b hab).2 hb, hab⟩
  have h1 : ∑ k ∈ S.filter (fun k => ¬a < k), 2 ^ k < 2 ^ a := by
    have geo : ∀ n, ∑ k ∈ range n, 2 ^ k < 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, pow_succ]; omega
    refine lt_of_le_of_lt (sum_le_sum_of_subset fun k hk => mem_range.2 ?_) (geo a)
    obtain ⟨hk, hka⟩ := mem_filter.1 hk
    have : k ≠ a := fun e => haS (e ▸ hk)
    omega
  have h2 : 2 ^ a ≤ ∑ k ∈ T.filter (fun k => ¬a < k), 2 ^ k :=
    single_le_sum (f := fun k => 2 ^ k) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨haT, lt_irrefl a⟩)
  rw [he] at hS
  omega

def idx (q : ℕ × ℕ) : ℕ := (11 - q.1) * 19 + (18 - q.2)

def ones (x : ℕ → ℕ → Bool) : Finset ℕ :=
  ((range 12 ×ˢ range 19).filter fun q => x q.1 q.2 = true).image idx

def value (x : ℕ → ℕ → Bool) : ℕ := ∑ k ∈ ones x, 2 ^ k

theorem mem_ones (x : ℕ → ℕ → Bool) {v p : ℕ} (hv : v < 12) (hp : p < 19) :
    idx (v, p) ∈ ones x ↔ x v p = true := by
  unfold ones
  rw [mem_image]
  constructor
  · rintro ⟨⟨w, q⟩, h, e⟩
    rw [mem_filter, mem_product, mem_range, mem_range] at h
    obtain ⟨⟨hw, hq⟩, hx⟩ := h
    simp only [idx] at e hw hq
    obtain rfl : w = v := by omega
    obtain rfl : q = p := by omega
    exact hx
  · intro h
    exact ⟨(v, p), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hv, mem_range.2 hp⟩, h⟩, rfl⟩

theorem value_lt {x y : ℕ → ℕ → Bool} {v p : ℕ} (hv : v < 12) (hp : p < 19)
    (hy : y v p = true) (hx : x v p = false)
    (hrow : ∀ w < v, ∀ q < 19, x w q = y w q) (hcol : ∀ q < p, x v q = y v q) :
    value x < value y := by
  refine sum_two_pow_lt (a := idx (v, p)) ((mem_ones y hv hp).2 hy)
    (by rw [mem_ones x hv hp, hx]; simp) fun b hb => ?_
  by_cases h : ∃ w < 12, ∃ q < 19, b = idx (w, q)
  swap
  · have no : ∀ z : ℕ → ℕ → Bool, b ∉ ones z := by
      intro z hz
      obtain ⟨⟨w, q⟩, hm, e⟩ := mem_image.1 hz
      rw [mem_filter, mem_product, mem_range, mem_range] at hm
      exact h ⟨w, hm.1.1, q, hm.1.2, e.symm⟩
    exact iff_of_false (no x) (no y)
  obtain ⟨w, hw, q, hq, rfl⟩ := h
  rw [mem_ones x hw hq, mem_ones y hw hq]
  simp only [idx] at hb
  have : w < v ∨ w = v ∧ q < p := by omega
  rcases this with h | ⟨rfl, h⟩
  · rw [hrow w h q hq]
  · rw [hcol q h]

/-! ### The three sets -/

theorem type_exists : ∀ a < 4, ∀ b < 4, ∀ c < 4, ∀ t < 4, 1 ≤ c → c ≤ b → b ≤ a → t ≤ c →
    a + b ≤ 4 + t → ∃ j ∈ List.range 17, typ j = (a, b, c, t) := by
  intro a ha b hb c hc t ht h1 h2 h3 h4 h5
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases t <;>
    first | omega | decide

/-- some three distinct members have the intersection sizes of type `j` -/
def HasType (F : Finset (Finset ℕ)) (j : ℕ) : Prop :=
  j < 17 ∧ ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    (A ∩ B).card = (typ j).1 ∧ (A ∩ C).card = (typ j).2.1 ∧ (B ∩ C).card = (typ j).2.2.1 ∧
    (A ∩ B ∩ C).card = (typ j).2.2.2

theorem hasType_exists (F : Finset (Finset ℕ)) (hF : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) : ∃ j, HasType F j := by
  have two : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → 1 ≤ (A ∩ B).card ∧ (A ∩ B).card ≤ 3 := by
    intro A hA B hB hne
    refine ⟨card_pos.2 (hi A hA B hB), ?_⟩
    by_contra h
    have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by rw [h4 A hA]; omega)
    have h2 : A ⊆ B := h1 ▸ inter_subset_right
    exact hne (eq_of_subset_of_card_le h2 (by rw [h4 A hA, h4 B hB]))
  have mk : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      (A ∩ C).card ≤ (A ∩ B).card → (B ∩ C).card ≤ (A ∩ C).card → ∃ j, HasType F j := by
    intro A hA B hB C hC hab hac hbc h1 h2
    have t2 : (A ∩ B ∩ C).card ≤ (B ∩ C).card :=
      card_le_card (inter_subset_inter_right inter_subset_right)
    have hu : (A ∩ B).card + (A ∩ C).card ≤ 4 + (A ∩ B ∩ C).card := by
      have e : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by
        ext x; simp only [mem_inter]; tauto
      have := card_union_add_card_inter (A ∩ B) (A ∩ C)
      rw [e] at this
      have le : ((A ∩ B) ∪ (A ∩ C)).card ≤ 4 :=
        (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (h4 A hA).le
      omega
    obtain ⟨j, hj, ht⟩ := type_exists (A ∩ B).card (by have := two A hA B hB hab; omega)
      (A ∩ C).card (by have := two A hA C hC hac; omega)
      (B ∩ C).card (by have := two B hB C hC hbc; omega)
      (A ∩ B ∩ C).card (by have := two B hB C hC hbc; omega)
      (two B hB C hC hbc).1 h2 h1 t2 hu
    refine ⟨j, List.mem_range.1 hj, A, hA, B, hB, C, hC, hab, hac, hbc, ?_⟩
    simp [ht]
  obtain ⟨S, hS, hS3⟩ := exists_subset_card_eq (show 3 ≤ F.card by omega)
  obtain ⟨A, B, C, hab, hac, hbc, rfl⟩ := card_eq_three.1 hS3
  have hA : A ∈ F := hS (by simp)
  have hB : B ∈ F := hS (by simp)
  have hC : C ∈ F := hS (by simp)
  have eBA := inter_comm B A
  have eCA := inter_comm C A
  have eCB := inter_comm C B
  rcases le_total (A ∩ C).card (A ∩ B).card with h1 | h1 <;>
    rcases le_total (B ∩ C).card (A ∩ C).card with h2 | h2 <;>
    rcases le_total (B ∩ C).card (A ∩ B).card with h3 | h3
  all_goals first
    | exact mk A hA B hB C hC hab hac hbc (by omega) (by omega)
    | exact mk B hB A hA C hC hab.symm hbc hac (by rw [eBA]; omega) (by omega)
    | exact mk A hA C hC B hB hac hab hbc.symm (by omega) (by rw [eCB]; omega)
    | exact mk C hC A hA B hB hac.symm hbc.symm hab (by rw [eCA, eCB]; omega)
        (by rw [eCB]; omega)
    | exact mk B hB C hC A hA hbc hab.symm hac.symm (by rw [eBA]; omega)
        (by rw [eBA, eCA]; omega)
    | exact mk C hC B hB A hA hbc.symm hac.symm hab.symm (by rw [eCA, eCB]; omega)
        (by rw [eBA, eCA]; omega)

/-- three sets whose sizes are a rearrangement of type `j` have type `j` in some order -/
theorem hasType_of_perm {F : Finset (Finset ℕ)} {j k : ℕ} (hj : j < 17) (hk : k < 6)
    {A B C : Finset ℕ} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) (hab : A ≠ B) (hac : A ≠ C)
    (hbc : B ≠ C)
    (h : ((A ∩ B).card, (A ∩ C).card, (B ∩ C).card)
      = perm k (typ j).1 (typ j).2.1 (typ j).2.2.1)
    (ht : (A ∩ B ∩ C).card = (typ j).2.2.2) : HasType F j := by
  have e3 : ∀ X Y Z : Finset ℕ, (∀ x, x ∈ X ∩ Y ∩ Z ↔ x ∈ A ∩ B ∩ C) →
      (X ∩ Y ∩ Z).card = (typ j).2.2.2 := fun X Y Z h => (congrArg card (Finset.ext h)).trans ht
  have eBA := inter_comm B A
  have eCA := inter_comm C A
  have eCB := inter_comm C B
  refine ⟨hj, ?_⟩
  match k, hk with
  | 0, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨A, hA, B, hB, C, hC, hab, hac, hbc, h.1, h.2.1, h.2.2, ht⟩
  | 1, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨B, hB, A, hA, C, hC, hab.symm, hbc, hac, by rw [eBA]; exact h.1, h.2.2, h.2.1,
      e3 _ _ _ fun x => by simp only [mem_inter]; tauto⟩
  | 2, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨A, hA, C, hC, B, hB, hac, hab, hbc.symm, h.2.1, h.1, by rw [eCB]; exact h.2.2,
      e3 _ _ _ fun x => by simp only [mem_inter]; tauto⟩
  | 3, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨B, hB, C, hC, A, hA, hbc, hab.symm, hac.symm, h.2.2, by rw [eBA]; exact h.1,
      by rw [eCA]; exact h.2.1, e3 _ _ _ fun x => by simp only [mem_inter]; tauto⟩
  | 4, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨C, hC, A, hA, B, hB, hac.symm, hbc.symm, hab, by rw [eCA]; exact h.2.1,
      by rw [eCB]; exact h.2.2, h.1, e3 _ _ _ fun x => by simp only [mem_inter]; tauto⟩
  | 5, _ =>
    simp only [perm, Prod.mk.injEq] at h
    exact ⟨C, hC, B, hB, A, hA, hbc.symm, hac.symm, hab.symm, by rw [eCB]; exact h.2.2,
      by rw [eCA]; exact h.2.1, by rw [eBA]; exact h.1,
      e3 _ _ _ fun x => by simp only [mem_inter]; tauto⟩

/-! ### The model -/

/-- A counterexample to `NoTwelve` gives a model of one of the seventeen cases. -/
theorem exists_model (F : Finset (Finset ℕ)) (hF : F.card = 12) (h4 : ∀ A ∈ F, A.card = 4)
    (hi : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) (hd : ∀ p, (F.filter fun A => p ∈ A).card ≤ 5)
    (hbad : ∀ S ⊆ F, S.Nonempty → S.card ≤ 4 →
      15 * (F.filter fun A => A ⊆ S.biUnion id).card + 17 * (S.biUnion id).card < 84 * S.card) :
    ∃ cs, cs < 17 ∧ Nonempty (Model cs) := by
  classical
  have hex := hasType_exists F hF h4 hi
  set cs := Nat.find hex with hcs
  have hmin : ∀ j < cs, ¬HasType F j := fun j hj => Nat.find_min hex hj
  obtain ⟨hcs17, A, hA, B, hB, C, hC, hab, hac, hbc, sab, sac, sbc, sabc⟩ :
      HasType F cs := Nat.find_spec hex
  refine ⟨cs, hcs17, ?_⟩
  set U := F.biUnion id with hU
  have hsubU : ∀ X ∈ F, X ⊆ U := fun X hX => subset_biUnion_of_mem id hX
  -- the labelling of the points
  obtain ⟨f0, hf0inj, hf0⟩ : ∃ f : ℕ → ℕ, Set.InjOn f U ∧ ∀ u ∈ U,
      f u ∈ range 19 ∧ (canon cs 0 (f u), canon cs 1 (f u), canon cs 2 (f u))
        = (decide (u ∈ A), decide (u ∈ B), decide (u ∈ C)) := by
    refine transport U (range 19) (fun u => (decide (u ∈ A), decide (u ∈ B), decide (u ∈ C)))
      (fun q => (canon cs 0 q, canon cs 1 q, canon cs 2 q))
      (by rw [card_range]; exact card_points F hF h4 hi hd) ?_
    obtain ⟨c0, c1, c2, c01, c02, c12, c012⟩ := canon_counts cs hcs17
    rw [cnt] at c0 c1 c2 c01 c02 c12 c012
    have fm : ∀ X ∈ F, ∀ q : ℕ → Prop, [DecidablePred q] → (∀ u, q u ↔ u ∈ X) →
        U.filter q = X := by
      intro X hX q _ hq
      ext u
      rw [mem_filter, hq]
      exact ⟨fun h => h.2, fun h => ⟨hsubU X hX h, h⟩⟩
    have fi : ∀ X ∈ F, ∀ Y : Finset ℕ, ∀ q : ℕ → Prop, [DecidablePred q] →
        (∀ u, q u ↔ u ∈ X ∩ Y) → U.filter q = X ∩ Y := by
      intro X hX Y q _ hq
      ext u
      rw [mem_filter, hq]
      exact ⟨fun h => h.2, fun h => ⟨hsubU X hX (mem_inter.1 h).1, h⟩⟩
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [c0, fm A hA _ fun u => by simp, h4 A hA]
    · rw [c1, fm B hB _ fun u => by simp, h4 B hB]
    · rw [c2, fm C hC _ fun u => by simp, h4 C hC]
    · rw [c01, fi A hA B _ fun u => by simp, sab]
    · rw [c02, fi A hA C _ fun u => by simp, sac]
    · rw [c12, fi B hB C _ fun u => by simp, sbc]
    · rw [c012, show U.filter (fun u => (decide (u ∈ A) && decide (u ∈ B) && decide (u ∈ C))
          = true) = A ∩ B ∩ C from ?_, sabc]
      rw [inter_assoc]
      exact fi A hA (B ∩ C) _ fun u => by simp [and_assoc]
  -- admissible pairs of an ordering of the sets and a labelling of the points
  let E : (Fin 12 → F) → ℕ → Finset ℕ := fun e v => if h : v < 12 then (e ⟨v, h⟩).1 else ∅
  let H : (U → Fin 19) → ℕ → ℕ := fun f u => if h : u ∈ U then (f ⟨u, h⟩).1 else 0
  let X : (Fin 12 → F) → (U → Fin 19) → ℕ → ℕ → Bool :=
    fun e f v p => decide (p ∈ (E e v).image (H f))
  let Adm : (Fin 12 → F) × (U → Fin 19) → Prop := fun q =>
    Function.Injective q.1 ∧ Function.Injective q.2 ∧
      ∀ v < 3, ∀ p < 19, X q.1 q.2 v p = canon cs v p
  have hE : ∀ e v, ∀ h : v < 12, E e v = (e ⟨v, h⟩).1 := fun e v h => dif_pos h
  have hEF : ∀ e v, v < 12 → E e v ∈ F := fun e v h => by
    rw [hE e v h]; exact (e ⟨v, h⟩).2
  have hHlt : ∀ f u, H f u < 19 := by
    intro f u
    simp only [H]
    split
    · exact Fin.isLt _
    · omega
  have hHinj : ∀ f : U → Fin 19, Function.Injective f → Set.InjOn (H f) U := by
    intro f hf a ha b hb h
    rw [mem_coe] at ha hb
    simp only [H, dif_pos ha, dif_pos hb] at h
    exact congrArg Subtype.val (hf (Fin.ext h))
  have hex0 : ∃ q, Adm q := by
    set R := F \ {A, B, C} with hR
    have h3 : ({A, B, C} : Finset (Finset ℕ)) ⊆ F := by
      intro Y hY
      simp only [mem_insert, mem_singleton] at hY
      rcases hY with rfl | rfl | rfl <;> assumption
    have hRc : R.card = 9 := by
      rw [hR, card_sdiff_of_subset h3, hF, card_eq_three.2 ⟨A, B, C, hab, hac, hbc, rfl⟩]
    set L := A :: B :: C :: R.toList with hL
    have hLl : L.length = 12 := by simp [hL, hRc]
    have hLn : L.Nodup := by
      simp only [hL, List.nodup_cons, List.mem_cons, mem_toList, hR, mem_sdiff, mem_insert,
        mem_singleton]
      refine ⟨?_, ?_, ?_, nodup_toList _⟩
      · simp [hab, hac]
      · simp [hbc]
      · simp
    have hLF : ∀ Y ∈ L, Y ∈ F := by
      intro Y hY
      simp only [hL, List.mem_cons, mem_toList, hR, mem_sdiff] at hY
      rcases hY with rfl | rfl | rfl | h
      exacts [hA, hB, hC, h.1]
    let e : Fin 12 → F := fun i =>
      ⟨L[i.1]'(by omega), hLF _ (List.getElem_mem _)⟩
    have hf0lt : ∀ u : U, f0 u.1 < 19 := fun u => mem_range.1 (hf0 u.1 u.2).1
    let f : U → Fin 19 := fun u => ⟨f0 u.1, hf0lt u⟩
    have hf : Function.Injective f := by
      intro a b h
      exact Subtype.ext (hf0inj a.2 b.2 (Fin.mk.inj_iff.1 h))
    refine ⟨(e, f), ?_, hf, ?_⟩
    · intro i j h
      have := congrArg Subtype.val h
      exact Fin.ext ((List.Nodup.getElem_inj_iff hLn).1 this)
    intro v hv p hp
    have himg : ∀ Y ∈ F, ∀ Q : ℕ → Bool, (∀ u ∈ U, Q (f0 u) = decide (u ∈ Y)) →
        (∀ q < 19, Q q = true → ∃ u ∈ Y, f0 u = q) → decide (p ∈ Y.image (H f)) = Q p := by
      intro Y hY Q h1 h2
      have hHY : ∀ u ∈ Y, H f u = f0 u := fun u hu => dif_pos (hsubU Y hY hu)
      rw [Bool.eq_iff_iff, decide_eq_true_eq, mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [hHY u hu, h1 u (hsubU Y hY hu), decide_eq_true_eq]
        exact hu
      · intro hQ
        obtain ⟨u, hu, e⟩ := h2 p hp hQ
        exact ⟨u, hu, (hHY u hu).trans e⟩
    -- the canonical set is the image of the set itself
    have onto : ∀ Y ∈ F, ∀ Q : ℕ → Bool, (∀ u ∈ U, Q (f0 u) = decide (u ∈ Y)) →
        ((range 19).filter fun q => Q q = true).card = 4 →
        ∀ q < 19, Q q = true → ∃ u ∈ Y, f0 u = q := by
      intro Y hY Q h1 hc q hq hQ
      have hsub : Y.image f0 ⊆ (range 19).filter fun q => Q q = true := by
        intro r hr
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hr
        have huU := hsubU Y hY hu
        exact mem_filter.2 ⟨(hf0 u huU).1, by rw [h1 u huU]; simpa using hu⟩
      have heq : Y.image f0 = (range 19).filter fun q => Q q = true :=
        eq_of_subset_of_card_le hsub (by
          rw [hc, card_image_of_injOn (hf0inj.mono (by exact_mod_cast hsubU Y hY)), h4 Y hY])
      have : q ∈ Y.image f0 := by
        rw [heq]; exact mem_filter.2 ⟨mem_range.2 hq, hQ⟩
      exact mem_image.1 this
    have q0 : ∀ u ∈ U, canon cs 0 (f0 u) = decide (u ∈ A) :=
      fun u hu => congrArg Prod.fst (hf0 u hu).2
    have q1 : ∀ u ∈ U, canon cs 1 (f0 u) = decide (u ∈ B) :=
      fun u hu => congrArg (fun t => t.2.1) (hf0 u hu).2
    have q2 : ∀ u ∈ U, canon cs 2 (f0 u) = decide (u ∈ C) :=
      fun u hu => congrArg (fun t => t.2.2) (hf0 u hu).2
    obtain ⟨c0, c1, c2, -⟩ := canon_counts cs hcs17
    rw [cnt] at c0 c1 c2
    change decide (p ∈ (E e v).image (H f)) = canon cs v p
    rw [hE e v (by omega)]
    match v, hv with
    | 0, _ => exact himg A hA _ q0 (onto A hA _ q0 c0)
    | 1, _ => exact himg B hB _ q1 (onto B hB _ q1 c1)
    | 2, _ => exact himg C hC _ q2 (onto C hC _ q2 c2)
  -- take the pair with the largest incidence matrix
  obtain ⟨⟨e, f⟩, hmem, hmax⟩ := exists_max_image (univ.filter Adm)
    (fun q => value (X q.1 q.2)) (by
      obtain ⟨q, hq⟩ := hex0
      exact ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩⟩)
  obtain ⟨he, hf, hfix⟩ : Adm (e, f) := (mem_filter.1 hmem).2
  change Function.Injective e at he
  change Function.Injective f at hf
  change ∀ v < 3, ∀ p < 19, X e f v p = canon cs v p at hfix
  have hle : ∀ e' f', Adm (e', f') → value (X e' f') ≤ value (X e f) := fun e' f' h =>
    hmax (e', f') (mem_filter.2 ⟨mem_univ _, h⟩)
  have hEU : ∀ v < 12, E e v ⊆ U := fun v hv => hsubU _ (hEF e v hv)
  have hEinj : ∀ v < 12, ∀ w < 12, v ≠ w → E e v ≠ E e w := by
    intro v hv w hw hne h
    rw [hE e v hv, hE e w hw] at h
    exact hne (Fin.mk.inj_iff.1 (he (Subtype.ext h)))
  have hHi := hHinj f hf
  have hmemX : ∀ v p, X e f v p = true ↔ p ∈ (E e v).image (H f) := fun v p => by
    simp [X]
  -- counting points
  have hcount : ∀ (q : ℕ → Bool) (Y : Finset ℕ), Y ⊆ U →
      (∀ p < 19, q p = true ↔ p ∈ Y.image (H f)) → (List.range 19).countP q = Y.card := by
    intro q Y hY hq
    rw [cnt, ← card_image_of_injOn (hHi.mono (by exact_mod_cast hY) : Set.InjOn (H f) Y)]
    congr 1
    ext p
    rw [mem_filter, mem_range]
    constructor
    · exact fun h => (hq p h.1).1 h.2
    · intro h
      obtain ⟨u, -, rfl⟩ := mem_image.1 h
      exact ⟨hHlt f u, (hq _ (hHlt f u)).2 h⟩
  have himginter : ∀ v < 12, ∀ w < 12, ∀ p, (X e f v p && X e f w p) = true ↔
      p ∈ (E e v ∩ E e w).image (H f) := by
    intro v hv w hw p
    rw [image_inter_of_injOn _ _ (hHi.mono (by
      rw [← coe_union]; exact_mod_cast union_subset (hEU v hv) (hEU w hw))), mem_inter,
      Bool.and_eq_true, hmemX, hmemX]
  have hinter : ∀ v < 12, ∀ w < 12,
      (List.range 19).countP (fun p => X e f v p && X e f w p) = (E e v ∩ E e w).card :=
    fun v hv w hw => hcount _ _ (inter_subset_left.trans (hEU v hv))
      fun p _ => himginter v hv w hw p
  refine ⟨{ x := X e f, cs_lt := hcs17, size := ?_, deg := ?_, meet := ?_, distinct := ?_,
            nored := ?_, excl := ?_, fixed := hfix, rowLex := ?_, colLex := ?_ }⟩
  · intro v hv
    rw [hcount _ (E e v) (hEU v hv) fun p _ => hmemX v p, h4 _ (hEF e v hv)]
  · intro p _
    rw [cnt]
    by_cases h : ∃ u ∈ U, H f u = p
    swap
    · rw [filter_false_of_mem, card_empty]
      · omega
      intro v hv hx
      rw [mem_range] at hv
      obtain ⟨u, hu, e⟩ := mem_image.1 ((hmemX v p).1 hx)
      exact h ⟨u, hEU v hv hu, e⟩
    obtain ⟨u, hu, rfl⟩ := h
    refine le_trans (card_le_card_of_injOn (E e) (t := F.filter fun Y => u ∈ Y) ?_ ?_) (hd u)
    · intro v hv
      rw [mem_coe, mem_filter, mem_range] at hv
      obtain ⟨u', hu', e'⟩ := mem_image.1 ((hmemX v _).1 hv.2)
      have : u' = u := hHi (mem_coe.2 (hEU v hv.1 hu')) (mem_coe.2 hu) e'
      exact mem_coe.2 (mem_filter.2 ⟨hEF e v hv.1, this ▸ hu'⟩)
    · intro v hv w hw h
      rw [mem_coe, mem_filter, mem_range] at hv hw
      by_contra hne
      exact hEinj v hv.1 w hw.1 hne h
  · intro v hv w hw _
    obtain ⟨u, hu⟩ := hi _ (hEF e v hv) _ (hEF e w hw)
    refine ⟨H f u, hHlt f u, ?_⟩
    rw [← Bool.and_eq_true, himginter v hv w hw]
    exact mem_image_of_mem _ hu
  · intro v hv w hw hne
    rw [hinter v hv w hw]
    by_contra h
    have hv4 := h4 _ (hEF e v hv)
    have h1 : E e v ∩ E e w = E e v := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : E e v ⊆ E e w := h1 ▸ inter_subset_right
    exact hEinj v hv w hw hne (eq_of_subset_of_card_le h2 (by rw [hv4, h4 _ (hEF e w hw)]))
  · intro m _ hk2 hk4
    set I := (bits m).toFinset with hI
    have hIc : I.card = (bits m).length :=
      List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)
    have hI12 : ∀ v ∈ I, v < 12 := fun v hv => mem_bits (List.mem_toFinset.1 hv)
    set S := I.image (E e) with hS
    have hSc : S.card = (bits m).length := by
      rw [← hIc, hS]
      refine card_image_of_injOn fun v hv w hw h => ?_
      by_contra hne
      exact hEinj v (hI12 v hv) w (hI12 w hw) hne h
    have hSF : S ⊆ F := by
      intro Y hY
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hY
      exact hEF e v (hI12 v hv)
    set Z := S.biUnion id with hZ
    have hZU : Z ⊆ U := by
      intro u hu
      obtain ⟨Y, hY, huY⟩ := mem_biUnion.1 hu
      exact hsubU Y (hSF hY) huY
    have hany : ∀ p, ((bits m).any fun v => X e f v p) = true ↔ p ∈ Z.image (H f) := by
      intro p
      rw [List.any_eq_true, mem_image]
      constructor
      · rintro ⟨v, hv, hx⟩
        obtain ⟨u, hu, e'⟩ := mem_image.1 ((hmemX v p).1 hx)
        exact ⟨u, mem_biUnion.2 ⟨E e v, mem_image_of_mem _ (List.mem_toFinset.2 hv), hu⟩, e'⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨Y, hY, huY⟩ := mem_biUnion.1 hu
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hY
        exact ⟨v, List.mem_toFinset.1 hv, (hmemX v _).2 (mem_image_of_mem _ huY)⟩
    have hbad' := hbad S hSF (card_pos.1 (by omega)) (by omega)
    rw [hcount _ Z hZU fun p _ => hany p]
    rw [← hZ, hSc] at hbad'
    have hins : (bits m).length + insN (X e f) m ≤ (F.filter fun Y => Y ⊆ Z).card := by
      set J := (range 12).filter fun w => (!m.testBit w) = true ∧
        ((List.range 19).all fun p => !X e f w p || (bits m).any fun v => X e f v p) = true
        with hJ
      have hJc : insN (X e f) m = J.card := by
        unfold insN
        rw [List.countP_filter, cnt]
        congr 1
        ext w
        simp only [hJ, mem_filter, Bool.and_eq_true]
        tauto
      have hdis : Disjoint I J := by
        rw [disjoint_left]
        intro v hv hvJ
        have h1 := (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
        have h2 := (mem_filter.1 hvJ).2.1
        rw [h1] at h2
        exact Bool.false_ne_true h2
      have hIJ : I ∪ J ⊆ (range 12).filter fun v => E e v ⊆ Z := by
        intro v hv
        rcases mem_union.1 hv with hv | hv
        · refine mem_filter.2 ⟨mem_range.2 (hI12 v hv), fun u hu => ?_⟩
          exact mem_biUnion.2 ⟨E e v, mem_image_of_mem _ hv, hu⟩
        obtain ⟨hv12, -, hall⟩ := mem_filter.1 hv
        refine mem_filter.2 ⟨hv12, fun u hu => ?_⟩
        rw [mem_range] at hv12
        have h1 := List.all_eq_true.1 hall (H f u) (List.mem_range.2 (hHlt f u))
        rw [(hmemX v _).2 (mem_image_of_mem _ hu)] at h1
        simp only [Bool.not_true, Bool.false_or] at h1
        obtain ⟨u', hu', e'⟩ := mem_image.1 ((hany _).1 h1)
        have : u' = u := hHi (mem_coe.2 (hZU hu')) (mem_coe.2 (hEU v hv12 hu)) e'
        exact this ▸ hu'
      have hcard := card_le_card hIJ
      rw [card_union_of_disjoint hdis, hIc, ← hJc] at hcard
      refine hcard.trans (card_le_card_of_injOn (E e) ?_ ?_)
      · intro v hv
        rw [mem_coe, mem_filter, mem_range] at hv
        exact mem_coe.2 (mem_filter.2 ⟨hEF e v hv.1, hv.2⟩)
      · intro v hv w hw h
        rw [mem_coe, mem_filter, mem_range] at hv hw
        by_contra hne
        exact hEinj v hv.1 w hw.1 hne h
    omega
  · intro a b c hab' hbc' hc j hj k hk hsizes htri
    have ha : a < 12 := by omega
    have hb : b < 12 := by omega
    rw [hinter a ha b hb, hinter a ha c hc, hinter b hb c hc] at hsizes
    have h3 : (List.range 19).countP (fun p => X e f a p && X e f b p && X e f c p)
        = (E e a ∩ E e b ∩ E e c).card := by
      refine hcount _ _ ((inter_subset_left.trans inter_subset_left).trans (hEU a ha)) fun p _ => ?_
      rw [image_inter_of_injOn _ _ (hHi.mono (by
        rw [← coe_union]
        exact_mod_cast union_subset (inter_subset_left.trans (hEU a ha)) (hEU c hc))), mem_inter,
        ← himginter a ha b hb, ← hmemX, Bool.and_eq_true]
    rw [h3] at htri
    exact hmin j hj (hasType_of_perm (by omega) hk (hEF e a ha) (hEF e b hb) (hEF e c hc)
      (hEinj a ha b hb (by omega)) (hEinj a ha c hc (by omega)) (hEinj b hb c hc (by omega))
      hsizes htri)
  · intro v hv3 hv11 p hp hpre hnext
    by_contra hcur
    rw [Bool.not_eq_true] at hcur
    set σ := Equiv.swap (⟨v, by omega⟩ : Fin 12) ⟨v + 1, by omega⟩ with hσ
    have hrow : ∀ w q, ∀ hw : w < 12, X (e ∘ σ) f w q = X e f (σ ⟨w, hw⟩).1 q := by
      intro w q hw
      simp only [X]
      rw [hE (e ∘ σ) w hw, hE e _ (σ ⟨w, hw⟩).2]
      rfl
    have hfixσ : ∀ w, ∀ hw : w < 12, w ≠ v → w ≠ v + 1 → (σ ⟨w, hw⟩).1 = w := by
      intro w hw h1 h2
      rw [hσ, Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
    have hadm : Adm (e ∘ σ, f) := by
      refine ⟨he.comp σ.injective, hf, fun w hw q hq => ?_⟩
      change X (e ∘ σ) f w q = canon cs w q
      rw [hrow w q (by omega), hfixσ w (by omega) (by omega) (by omega)]
      exact hfix w hw q hq
    refine absurd (hle _ _ hadm) (not_le.2 (value_lt (v := v) (p := p) (by omega) hp ?_ hcur
      (fun w hw q _ => ?_) (fun q hq => ?_)))
    · rw [hrow v p (by omega), hσ, Equiv.swap_apply_left]
      exact hnext
    · rw [hrow w q (by omega), hfixσ w (by omega) (by omega) (by omega)]
    · rw [hrow v q (by omega), hσ, Equiv.swap_apply_left]
      exact hpre q hq
  · intro p hp hcan v hv hpre hnext
    by_contra hcur
    rw [Bool.not_eq_true] at hcur
    set τ := Equiv.swap (⟨p, by omega⟩ : Fin 19) ⟨p + 1, by omega⟩ with hτ
    have hcol : ∀ w q, ∀ hw : w < 12, ∀ hq : q < 19,
        X e (τ ∘ f) w q = X e f w (τ ⟨q, hq⟩).1 := by
      intro w q hw hq
      have hH : ∀ u ∈ E e w, H (τ ∘ f) u = (τ ⟨H f u, hHlt f u⟩).1 := by
        intro u hu
        have huU := hEU w hw hu
        simp only [H, dif_pos huU, Function.comp]
      simp only [X]
      rw [decide_eq_decide, mem_image, mem_image]
      constructor
      · rintro ⟨u, hu, h⟩
        refine ⟨u, hu, ?_⟩
        rw [hH u hu] at h
        have : τ ⟨H f u, hHlt f u⟩ = ⟨q, hq⟩ := Fin.ext h
        have := congrArg τ this
        rw [hτ, Equiv.swap_apply_self] at this
        rw [hτ]
        exact congrArg Fin.val this
      · rintro ⟨u, hu, h⟩
        refine ⟨u, hu, ?_⟩
        rw [hH u hu]
        have : (⟨H f u, hHlt f u⟩ : Fin 19) = τ ⟨q, hq⟩ := Fin.ext h
        rw [this, hτ, Equiv.swap_apply_self]
    have hfixτ : ∀ q, ∀ hq : q < 19, q ≠ p → q ≠ p + 1 → (τ ⟨q, hq⟩).1 = q := by
      intro q hq h1 h2
      rw [hτ, Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
    have hL : (τ ⟨p, by omega⟩).1 = p + 1 := by rw [hτ, Equiv.swap_apply_left]
    have hR : (τ ⟨p + 1, by omega⟩).1 = p := by rw [hτ, Equiv.swap_apply_right]
    have hadm : Adm (e, τ ∘ f) := by
      refine ⟨he, τ.injective.comp hf, fun w hw q hq => ?_⟩
      change X e (τ ∘ f) w q = canon cs w q
      rw [hcol w q (by omega) hq, hfix w hw _ (τ ⟨q, hq⟩).2]
      by_cases h1 : q = p
      · subst h1
        rw [hL, ← hcan w hw]
      by_cases h2 : q = p + 1
      · subst h2
        rw [hR, hcan w hw]
      rw [hfixτ q hq h1 h2]
    refine absurd (hle _ _ hadm) (not_le.2 (value_lt (v := v) (p := p) hv (by omega) ?_ hcur
      (fun w hw q hq => ?_) (fun q hq => ?_)))
    · rw [hcol v p hv (by omega), hL]
      exact hnext
    · rw [hcol w q (by omega) hq]
      by_cases h1 : q = p
      · subst h1
        rw [hL]; exact hpre w hw
      by_cases h2 : q = p + 1
      · subst h2
        rw [hR]; exact (hpre w hw).symm
      rw [hfixτ q hq h1 h2]
    · rw [hcol v q hv (by omega), hfixτ q (by omega) (by omega) (by omega)]

end NT
