import Hypergraph5.Target2
import Hypergraph5.Target5
import Hypergraph5.Target7

/-!
# Target 6: the lower bound `q(5) ≥ 12/65`
-/

namespace Hypergraph

theorem F_zero_mem : 0 ∈ F.V := by decide

theorem F_lt_ten : ∀ x ∈ F.V, x < 10 := by decide

/-- every vertex of `F` lies in a minimum transversal -/
theorem F_vertex_minT : ∀ v ∈ F.V, ∃ T, F.MinT T ∧ v ∈ T := by
  have key : ∀ v ∈ F.V, ∃ a ∈ F.V, ∃ b ∈ F.V,
      F.IsTransversal {v, a, b} ∧ ({v, a, b} : Finset ℕ).card = 3 := by decide
  intro v hv
  obtain ⟨a, _, b, _, h, hc⟩ := key v hv
  exact ⟨{v, a, b}, ⟨h, hc.trans F_τ.symm⟩, Finset.mem_insert_self _ _⟩

/-- `4k + 1` disjoint copies of `F` with `k` linking edges -/
def Hk (k : ℕ) : Hypergraph := link F 0 10 k F_zero_mem F_lt_ten

/-- the linking edge `i` is `{10 (4i + j) : j < 5}` -/
theorem Hk_linkEdge (i : ℕ) : linkEdge 0 10 i = (Finset.range 5).image (fun j => 10 * (4 * i + j)) :=
  rfl

theorem Hk_uniform (k : ℕ) : ∀ e ∈ (Hk k).E, e.card = 5 := (Hk k).uniform

theorem Hk_connected (k : ℕ) : (Hk k).Connected := link_connected _ _ F_connected

theorem Hk_card_V (k : ℕ) : (Hk k).V.card = 40 * k + 10 := by
  rw [Hk, link_card_V, F_card_V]; omega

theorem Hk_card_E (k : ℕ) : (Hk k).E.card = 25 * k + 6 := by
  rw [Hk, link_card_E, F_card_E]; omega

theorem Hk_τ_ge (k : ℕ) : 12 * k + 3 ≤ (Hk k).τ := by
  have := le_τ_link (G := F) (w := 0) (M := 10) (k := k) F_zero_mem F_lt_ten
  rw [F_τ] at this
  unfold Hk
  omega

theorem Hk_τ (k : ℕ) : (Hk k).τ = 12 * k + 3 := by
  rw [Hk, τ_link_eq F_zero_mem F_lt_ten (F_vertex_minT 0 F_zero_mem), F_τ]; omega

theorem Hk_identity (k : ℕ) : 65 * (Hk k).τ = 12 * ((Hk k).V.card + (Hk k).E.card) + 3 := by
  rw [Hk_τ, Hk_card_V, Hk_card_E]; omega

/-- lower-bound half: no `q < 12/65` works -/
theorem q_lower (q : ℚ) (hq : q < 12 / 65) (C : ℚ) :
    ∃ k, q * (((Hk k).V.card : ℚ) + (Hk k).E.card) + C < (Hk k).τ := by
  have hd : (0 : ℚ) < 12 - 65 * q := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C + 16 * q) / (12 - 65 * q))
  rw [div_lt_iff₀ hd] at hk
  refine ⟨k, ?_⟩
  rw [Hk_τ, Hk_card_V, Hk_card_E]
  push_cast
  linarith

/-- upper-bound half: `q = 491/2592` works -/
theorem q_upper (H : Hypergraph) (hcon : H.Connected) :
    (H.τ : ℚ) ≤ 491 / 2592 * ((H.V.card : ℚ) + H.E.card) + 9 / 2592 := by
  have h := theorem3 H hcon
  have h' : (2592 : ℚ) * H.τ ≤ 491 * ((H.V.card : ℚ) + H.E.card) + 9 := by exact_mod_cast h
  linarith

/-- the combined statement on the Erdős–Tuza constant of connected 5-uniform hypergraphs -/
theorem erdos_tuza_q5 :
    (∀ q : ℚ, q < 12 / 65 → ∀ C : ℚ, ∃ H : Hypergraph, H.Connected ∧
      q * ((H.V.card : ℚ) + H.E.card) + C < H.τ) ∧
    (∃ C : ℚ, ∀ H : Hypergraph, H.Connected →
      (H.τ : ℚ) ≤ 491 / 2592 * ((H.V.card : ℚ) + H.E.card) + C) := by
  refine ⟨fun q hq C => ?_, 9 / 2592, q_upper⟩
  obtain ⟨k, hk⟩ := q_lower q hq C
  exact ⟨Hk k, Hk_connected k, hk⟩

end Hypergraph
