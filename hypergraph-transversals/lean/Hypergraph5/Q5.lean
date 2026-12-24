import Mathlib.Tactic.LinearCombination
import Hypergraph5.Target6
import Hypergraph5.Target7
import Hypergraph5.Target12
import Hypergraph5.TH.Final

/-!
# The Erdős–Tuza constant `q(5)` of connected hypergraphs

`q(5)` is the least `q` such that `τ ≤ q (n + m) + o(n + m)` for all connected 5-uniform
hypergraphs. We prove `12/65 ≤ q(5) ≤ 46/243`, `q(5) ≤ c₅`, and that a single connected
hypergraph with `16 τ > 3 (n + m)` forces `q(5) > 12/65`.
-/

namespace Hypergraph

/-- `τ ≤ q (n + m) + o(n + m)` over connected hypergraphs -/
def Admissible (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ H : Hypergraph, H.Connected → N ≤ H.V.card + H.E.card →
    (H.τ : ℝ) ≤ (q + ε) * (H.V.card + H.E.card)

noncomputable def q5 : ℝ := sInf {q | Admissible q}

/-- linking copies of `G` shows that every admissible `q` is at least `4 τ / (4 (n+m) + 1)` -/
theorem le_of_admissible (G : Hypergraph) (hG : G.Connected) {q : ℝ} (hq : Admissible q) :
    4 * (G.τ : ℝ) / (4 * (G.V.card + G.E.card) + 1) ≤ q := by
  set s : ℝ := G.V.card + G.E.card with hs
  have hs0 : 0 ≤ s := by positivity
  set r : ℝ := 4 * G.τ / (4 * s + 1) with hr
  have hr4 : r * (4 * s + 1) = 4 * G.τ := div_mul_cancel₀ _ (by positivity)
  by_contra hlt
  push Not at hlt
  set ε := (r - q) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨N, hN⟩ := hq ε hε0
  obtain ⟨k, hk⟩ := exists_nat_gt (max (N : ℝ) ((q + ε) * s / ε))
  have hkN : N ≤ k := by exact_mod_cast ((le_max_left _ _).trans_lt hk).le
  have hk2 : (q + ε) * s < k * ε := (div_lt_iff₀ hε0).1 ((le_max_right _ _).trans_lt hk)
  obtain ⟨L, hL, hτ, hsize⟩ := linking_lemma G hG k
  have hsize' : (L.V.card : ℝ) + L.E.card = (4 * k + 1) * s + k := by
    rw [hs]; exact_mod_cast hsize
  have hτ' : (4 * (k : ℝ) + 1) * G.τ ≤ L.τ := by exact_mod_cast hτ
  have h := hN L hL (by rw [hsize]; omega)
  rw [hsize'] at h
  have e1 : (4 * (k : ℝ) + 1) * s + k = k * (4 * s + 1) + s := by ring
  rw [e1] at h
  have e2 : q + ε = r - ε := by rw [hε]; ring
  have h1 : (r - ε) * (k * (4 * s + 1)) = 4 * k * G.τ - ε * (k * (4 * s + 1)) := by
    linear_combination (k : ℝ) * hr4
  have h2 : (k : ℝ) * ε ≤ ε * (k * (4 * s + 1)) := by
    have : (0 : ℝ) ≤ ε * k * (4 * s) := by positivity
    nlinarith
  have h3 : (0 : ℝ) ≤ G.τ := Nat.cast_nonneg _
  have h4 : (q + ε) * (k * (4 * s + 1) + s) = (r - ε) * (k * (4 * s + 1)) + (q + ε) * s := by
    rw [e2]; ring
  rw [h4, h1] at h
  nlinarith

theorem twelve_le_of_admissible {q : ℝ} (hq : Admissible q) : 12 / 65 ≤ q := by
  have h := le_of_admissible F F_connected hq
  rw [F_τ, F_card_V, F_card_E] at h
  norm_num at h ⊢
  exact h

theorem admissible_fortySix : Admissible (46 / 243) := by
  intro ε hε
  refine ⟨0, fun H _ _ => ?_⟩
  have h : (243 : ℝ) * H.τ ≤ 46 * (H.V.card + H.E.card) := by
    exact_mod_cast H.twoFortyThree_unconditional
  have : (0 : ℝ) ≤ ε * (H.V.card + H.E.card) := by positivity
  nlinarith

theorem bddBelow_admissible : BddBelow {q | Admissible q} :=
  ⟨12 / 65, fun _ hq => twelve_le_of_admissible hq⟩

theorem q5_lower : 12 / 65 ≤ q5 :=
  le_csInf ⟨_, admissible_fortySix⟩ fun _ hq => twelve_le_of_admissible hq

theorem q5_upper : q5 ≤ 46 / 243 := csInf_le bddBelow_admissible admissible_fortySix

theorem q5_le_c5 : q5 ≤ c5 := by
  refine csInf_le bddBelow_admissible fun ε hε => ⟨1, fun H _ hN => ?_⟩
  have hs : (0 : ℝ) < H.V.card + H.E.card := by exact_mod_cast hN
  have hV : H.V.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hE : H.E = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he => ?_
      have h5 := H.uniform e he
      have := Finset.card_le_card (H.subset e he)
      rw [h0, Finset.card_empty] at this
      omega
    rw [h0, hE] at hN
    simp at hN
  have hmem : (H.τ : ℝ) / (H.V.card + H.E.card) ∈ ratios5 := ⟨H, hV, rfl⟩
  have h1 := le_csSup ⟨_, ratios5_le⟩ hmem
  rw [div_le_iff₀ hs] at h1
  have h2 : (0 : ℝ) ≤ ε * (H.V.card + H.E.card) := by positivity
  unfold c5
  nlinarith

/-- one connected violator of `16 τ ≤ 3 (n + m)` forces `q(5) > 12/65` -/
theorem q5_gt_of_violator (G : Hypergraph) (hG : G.Connected)
    (h : 3 * (G.V.card + G.E.card) < 16 * G.τ) : 12 / 65 < q5 := by
  have h1 : 4 * (G.τ : ℝ) / (4 * (G.V.card + G.E.card) + 1) ≤ q5 :=
    le_csInf ⟨_, admissible_fortySix⟩ fun _ hq => le_of_admissible G hG hq
  refine lt_of_lt_of_le ?_ h1
  have h2 : (3 : ℝ) * (G.V.card + G.E.card) + 1 ≤ 16 * G.τ := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ (G.V.card : ℝ) + G.E.card := by positivity
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem sixteen_of_q5_eq (h : q5 = 12 / 65) (G : Hypergraph) (hG : G.Connected) :
    16 * G.τ ≤ 3 * (G.V.card + G.E.card) := by
  by_contra hc
  have := q5_gt_of_violator G hG (by omega)
  linarith

end Hypergraph

#print axioms Hypergraph.q5_lower
#print axioms Hypergraph.q5_upper
#print axioms Hypergraph.q5_le_c5
#print axioms Hypergraph.sixteen_of_q5_eq
