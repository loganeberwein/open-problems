import CliqueFactors.Final
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Target 5: the complement reformulation
-/

namespace CliqueFactors

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- the BKT degree-sequence hypothesis; `e` lists the vertices, `e i` is the `(i+1)`-st:
`d_i ≥ (r−2)m + i` for `i < m` and `d_{m+1} ≥ (r−1)m` -/
def BKT (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (e : Fin (r * m) ≃ V) : Prop :=
  (∀ i : Fin (r * m), i.val + 1 < m → (r - 2) * m + (i.val + 1) ≤ G.degree (e i)) ∧
  (∀ i : Fin (r * m), i.val = m → (r - 1) * m ≤ G.degree (e i))

/-- the complement condition: `D_i ≤ 2m − 1 − i` for `i < m` and `D_{m+1} ≤ m − 1` -/
def CoBKT (F : SimpleGraph V) [DecidableRel F.Adj] (r m : ℕ) (e : Fin (r * m) ≃ V) : Prop :=
  (∀ i : Fin (r * m), i.val + 1 < m → F.degree (e i) ≤ 2 * m - 1 - (i.val + 1)) ∧
  (∀ i : Fin (r * m), i.val = m → F.degree (e i) + 1 ≤ m)

/-- the same condition as a counting statement, on a vertex set `W`; it needs no ordering -/
def Star (F : SimpleGraph V) (W : Finset V) (m : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i < m → (W.filter fun v => 2 * m - i ≤ deg F W v).card < i) ∧
  (W.filter fun v => m ≤ deg F W v).card ≤ m

/-- every function has a non-decreasing listing -/
theorem exists_sorted (f : V → ℕ) (n : ℕ) (h : Fintype.card V = n) :
    ∃ e : Fin n ≃ V, Monotone fun i => f (e i) := by
  set e0 := (Fintype.equivFinOfCardEq h).symm
  exact ⟨(Tuple.sort fun i => f (e0 i)).trans e0, Tuple.monotone_sort fun i => f (e0 i)⟩

theorem degree_add_degree_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Gᶜ.degree v + G.degree v + 1 = Fintype.card V := by
  rw [← deg_univ Gᶜ]
  exact deg_compl G v

/-- **Target 5**, degrees: `G` satisfies BKT iff its complement satisfies the complement condition
(along the same listing) -/
theorem bkt_iff_cobkt (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) : BKT G r m e ↔ CoBKT Gᶜ r m e := by
  have hn : Fintype.card V = r * m := by rw [← Fintype.card_congr e, Fintype.card_fin]
  have a1 : r * m = (r - 2) * m + 2 * m := by
    conv_lhs => rw [show r = (r - 2) + 2 by omega]
    rw [Nat.add_mul]
  have a2 : r * m = (r - 1) * m + m := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [Nat.add_one_mul]
  have key := fun v => degree_add_degree_compl G v
  refine and_congr (forall_congr' fun i => imp_congr_right fun hi => ?_)
    (forall_congr' fun i => imp_congr_right fun hi => ?_)
  · have := key (e i); omega
  · have := key (e i); omega

/-- a non-decreasing listing for `G` is non-increasing for the complement -/
theorem antitone_compl (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (e : Fin n ≃ V)
    (h : Monotone fun i => G.degree (e i)) : Antitone fun i => Gᶜ.degree (e i) := by
  intro i j hij
  have h1 := h hij
  have h2 := degree_add_degree_compl G (e i)
  have h3 := degree_add_degree_compl G (e j)
  simp only at h1 ⊢
  omega

/-- **Target 5**, factors: a `K_r`-factor of `G` is an equitable `m`-colouring of the complement -/
theorem cliqueFactor_iff_equitable (G : SimpleGraph V) (r m : ℕ) (hr : 1 ≤ r)
    (hn : Fintype.card V = r * m) : HasCliqueFactor G r ↔ HasEquitable Gᶜ m r := by
  refine ⟨fun ⟨P, hP, hd, hU⟩ => ?_, factor_of_hasEquitable⟩
  have hcard : P.card = m := by
    have h1 : (P.biUnion id).card = ∑ s ∈ P, s.card := card_biUnion hd
    have h2 : ∑ s ∈ P, s.card = P.card * r := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun s hs => (hP s hs).card_eq
    rw [hU, card_univ, hn, h2, mul_comm] at h1
    exact (Nat.eq_of_mul_eq_mul_right hr h1).symm
  have cover : ∀ v : V, ∃ s ∈ P, v ∈ s := fun v => by
    have : v ∈ P.biUnion id := by rw [hU]; exact mem_univ v
    exact mem_biUnion.1 this
  choose part hpart hmem using cover
  have uniq : ∀ v s, s ∈ P → v ∈ s → part v = s := fun v s hs hv => by
    by_contra h
    exact disjoint_left.1 (hd (mem_coe.2 (hpart v)) (mem_coe.2 hs) h) (hmem v) hv
  let q := P.equivFinOfCardEq hcard
  refine ⟨SimpleGraph.Coloring.mk (fun v => q ⟨part v, hpart v⟩) ?_, fun i => ?_⟩
  · intro a b hab e
    have e' : part a = part b := congrArg Subtype.val (q.injective e)
    rw [SimpleGraph.compl_adj] at hab
    exact hab.2 ((hP _ (hpart a)).isClique (hmem a) (e' ▸ hmem b) hab.1)
  · have hs := (q.symm i).2
    have : (univ.filter fun v => q ⟨part v, hpart v⟩ = i) = (q.symm i).1 := by
      ext v
      rw [mem_filter]
      constructor
      · rintro ⟨_, rfl⟩
        rw [q.symm_apply_apply]; exact hmem v
      · intro hv
        refine ⟨mem_univ _, ?_⟩
        have : (⟨part v, hpart v⟩ : P) = q.symm i := Subtype.ext (uniq v _ hs hv)
        rw [this, q.apply_symm_apply]
    change (univ.filter fun v => q ⟨part v, hpart v⟩ = i).card = r
    rw [this]
    exact (hP _ hs).card_eq

/-- for a non-increasing sequence, at least `j+1` entries are `≥ t` iff entry `j` is -/
theorem antitone_count {n : ℕ} {f : Fin n → ℕ} (hf : Antitone f) (t : ℕ) (j : Fin n) :
    j.val + 1 ≤ (univ.filter fun i => t ≤ f i).card ↔ t ≤ f j := by
  constructor
  · intro h
    by_contra hlt
    have : (univ.filter fun i => t ≤ f i) ⊆ Iio j := fun i hi => by
      rw [mem_Iio]
      by_contra hij
      have h1 := hf (not_lt.1 hij)
      have h2 := (mem_filter.1 hi).2
      omega
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have : Iic j ⊆ univ.filter fun i => t ≤ f i := fun i hi =>
      mem_filter.2 ⟨mem_univ _, h.trans (hf (mem_Iic.1 hi))⟩
    have := card_le_card this
    rwa [Fin.card_Iic] at this

/-- the sorted condition and the counting condition agree -/
theorem cobkt_iff_star (F : SimpleGraph V) [DecidableRel F.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) (he : Antitone fun i => F.degree (e i)) :
    CoBKT F r m e ↔ Star F univ m := by
  have count : ∀ t, (univ.filter fun v => t ≤ deg F univ v).card
      = (univ.filter fun i => t ≤ F.degree (e i)).card := fun t => by
    refine (card_equiv e fun i => ?_).symm
    simp only [mem_filter, mem_univ, true_and, deg_univ]
  have h2m : 2 * m ≤ r * m := Nat.mul_le_mul_right _ hr
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi him => ?_, ?_⟩
    · by_contra h
      rw [count, not_lt] at h
      have hj : i - 1 < r * m := by omega
      have := (antitone_count he (2 * m - i) ⟨i - 1, hj⟩).1 (by simp only; omega)
      have := h1 ⟨i - 1, hj⟩ (by simp only; omega)
      simp only at *
      omega
    · by_contra h
      rw [count, not_le] at h
      have hm : m < r * m := by
        have := card_filter_le (univ : Finset (Fin (r * m))) (fun i => m ≤ F.degree (e i))
        rw [card_univ, Fintype.card_fin] at this
        omega
      have := (antitone_count he m ⟨m, hm⟩).1 (by simp only; omega)
      have := h2 ⟨m, hm⟩ rfl
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra h
      have := (antitone_count he (2 * m - (i.val + 1)) i).2 (by omega)
      rw [← count] at this
      have := h1 (i.val + 1) (by omega) hi
      omega
    · by_contra h
      have := (antitone_count he m i).2 (by omega)
      rw [← count] at this
      omega

/-- BKT for `G` along a non-decreasing listing is the counting condition for the complement -/
theorem bkt_iff_star (G : SimpleGraph V) [DecidableRel G.Adj] (r m : ℕ) (hr : 2 ≤ r)
    (e : Fin (r * m) ≃ V) (he : Monotone fun i => G.degree (e i)) :
    BKT G r m e ↔ Star Gᶜ univ m :=
  (bkt_iff_cobkt G r m hr e).trans (cobkt_iff_star Gᶜ r m hr e (antitone_compl G e he))

end CliqueFactors
