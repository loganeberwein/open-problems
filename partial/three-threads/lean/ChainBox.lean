/-
Lemma 3.9 (three-threads.pdf): for a shape with four rows, the seven multisets
`M + {1123pp}, …, M + {ppL4L3L2L1}` satisfy the hypotheses of the box lemma.
-/
import Shapes

open Finset

namespace NaturalDescents

open BoxProof (Adm Dom)

/-- `M = [1,l1] + [2,l2] + [3,l3] + [4,l4]` -/
def chainM (l₁ l₂ l₃ l₄ : ℕ) : Multiset ℝ := seg 1 l₁ + seg 2 l₂ + seg 3 l₃ + seg 4 l₄

/-- the seven lists of six added elements, with `Lᵢ = lᵢ + 1` -/
def chainT (l₁ l₂ l₃ l₄ : ℕ) (p : ℝ) : Fin 7 → List ℝ :=
  ![[1, 1, 2, 3, p, p],
    [1, 1, 2, 3, p, (l₁ : ℝ) + 1],
    [1, 1, 2, 3, (l₂ : ℝ) + 1, (l₁ : ℝ) + 1],
    [1, 1, 2, (l₃ : ℝ) + 1, (l₂ : ℝ) + 1, (l₁ : ℝ) + 1],
    [1, 1, (l₄ : ℝ) + 1, (l₃ : ℝ) + 1, (l₂ : ℝ) + 1, (l₁ : ℝ) + 1],
    [1, p, (l₄ : ℝ) + 1, (l₃ : ℝ) + 1, (l₂ : ℝ) + 1, (l₁ : ℝ) + 1],
    [p, p, (l₄ : ℝ) + 1, (l₃ : ℝ) + 1, (l₂ : ℝ) + 1, (l₁ : ℝ) + 1]]

theorem countP_le_of_forall₂ (y : ℝ) {s t : List ℝ} (h : List.Forall₂ (· ≤ ·) s t) :
    Multiset.countP (y < ·) (s : Multiset ℝ) ≤ Multiset.countP (y < ·) (t : Multiset ℝ) := by
  induction h with
  | nil => exact le_rfl
  | @cons a b s t hab _ ih =>
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.countP_cons, Multiset.countP_cons]
    refine Nat.add_le_add ih ?_
    split
    · rw [if_pos (by linarith)]
    · exact Nat.zero_le _

/-- `[k, l] + {l+1} = {k} + ([k, l] + 1)` -/
theorem seg_shift (k l : ℕ) (h : k ≤ l + 1) :
    seg k l + {(l : ℝ) + 1} = {(k : ℝ)} + (seg k l).map (· + 1) := by
  have e : ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [seg_map_succ, e, add_comm (seg k l), Multiset.singleton_add, Multiset.singleton_add,
    ← seg_top h, seg_bot h]

/-- **Lemma 3.9**: the hypotheses of the box lemma with `L = l₁` and `β₀ = M + {1123pp}`. -/
theorem chain_box (l₁ l₂ l₃ l₄ : ℕ) (h21 : l₂ ≤ l₁) (h32 : l₃ ≤ l₂) (h43 : l₄ ≤ l₃)
    (h4 : 3 ≤ l₄) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ (l₂ : ℝ) + 1) (i : Fin 7) :
    let M := chainM l₁ l₂ l₃ l₄
    let β := fun j => M + (chainT l₁ l₂ l₃ l₄ p j : Multiset ℝ)
    Adm l₁ (M.card + 6) (β i) ∧ Dom (β 0) (β i) ∧ Dom (β i) ((β 0).map (· + 1)) := by
  intro M β
  have r1 : (3:ℝ) ≤ l₄ := by exact_mod_cast h4
  have r2 : (l₄:ℝ) ≤ l₃ := by exact_mod_cast h43
  have r3 : (l₃:ℝ) ≤ l₂ := by exact_mod_cast h32
  have r4 : (l₂:ℝ) ≤ l₁ := by exact_mod_cast h21
  have hlen : ∀ j, (chainT l₁ l₂ l₃ l₄ p j).length = 6 := by
    intro j; fin_cases j <;> rfl
  have hcard : ∀ j, (β j).card = M.card + 6 := by
    intro j
    simp only [β, Multiset.card_add, Multiset.coe_card, hlen]
  -- membership
  have hM : ∀ x ∈ M, (1:ℝ) ≤ x ∧ x ≤ (l₁:ℝ) + 1 := by
    intro x hx
    simp only [M, chainM, Multiset.mem_add] at hx
    rcases hx with ((hx | hx) | hx) | hx
    all_goals
      have h := mem_seg hx
      push_cast at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT : ∀ x ∈ chainT l₁ l₂ l₃ l₄ p i, (1:ℝ) ≤ x ∧ x ≤ (l₁:ℝ) + 1 := by
    intro x hx
    fin_cases i <;>
      simp only [chainT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith
  -- domination, position by position
  have mono : ∀ s t : Fin 7, List.Forall₂ (· ≤ ·) (chainT l₁ l₂ l₃ l₄ p s)
      (chainT l₁ l₂ l₃ l₄ p t) → ∀ y, Multiset.countP (y < ·) (β s) ≤ Multiset.countP (y < ·) (β t) := by
    intro s t h y
    simp only [β, Multiset.countP_add]
    exact Nat.add_le_add_left (countP_le_of_forall₂ y h) _
  have low : List.Forall₂ (· ≤ ·) (chainT l₁ l₂ l₃ l₄ p 0) (chainT l₁ l₂ l₃ l₄ p i) := by
    fin_cases i <;>
      simp only [chainT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        List.forall₂_cons, List.forall₂_nil_left_iff, and_true] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have up : List.Forall₂ (· ≤ ·) (chainT l₁ l₂ l₃ l₄ p i) (chainT l₁ l₂ l₃ l₄ p 6) := by
    fin_cases i <;>
      simp only [chainT, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        List.forall₂_cons, List.forall₂_nil_left_iff, and_true] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  -- the last multiset is `(M+1) + {1234pp}`
  have e6 : β 6 = M.map (· + 1) + (([1, 2, 3, 4, p, p] : List ℝ) : Multiset ℝ) := by
    have s1 := seg_shift 1 l₁ (by omega)
    have s2 := seg_shift 2 l₂ (by omega)
    have s3 := seg_shift 3 l₃ (by omega)
    have s4 := seg_shift 4 l₄ (by omega)
    push_cast at s1 s2 s3 s4
    have split : (chainT l₁ l₂ l₃ l₄ p 6 : Multiset ℝ)
        = {p} + {p} + {(l₄:ℝ)+1} + {(l₃:ℝ)+1} + {(l₂:ℝ)+1} + {(l₁:ℝ)+1} := by
      simp only [chainT, Matrix.cons_val, ← Multiset.cons_coe, Multiset.coe_nil,
        ← Multiset.singleton_add, add_zero, add_assoc]
    have split' : (([1, 2, 3, 4, p, p] : List ℝ) : Multiset ℝ)
        = {1} + {2} + {3} + {4} + {p} + {p} := by
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, add_zero,
        add_assoc]
    calc β 6 = (seg 1 l₁ + {(l₁:ℝ)+1}) + (seg 2 l₂ + {(l₂:ℝ)+1}) + (seg 3 l₃ + {(l₃:ℝ)+1})
          + (seg 4 l₄ + {(l₄:ℝ)+1}) + ({p} + {p}) := by
          simp only [β, M, chainM, split]; abel
      _ = _ := by
          rw [s1, s2, s3, s4, split']
          simp only [M, chainM, Multiset.map_add]
          abel
  refine ⟨⟨hcard i, fun x hx => ?_, fun a ha1 ha2 => ?_⟩,
    ⟨by rw [hcard, hcard], mono 0 i low⟩,
    ⟨by rw [Multiset.card_map, hcard, hcard], fun y => (mono i 6 up y).trans ?_⟩⟩
  · rcases Multiset.mem_add.1 hx with hx | hx
    exacts [hM x hx, hT x (Multiset.mem_coe.1 hx)]
  · refine Multiset.mem_add.2 (Or.inl ?_)
    simp only [M, chainM, Multiset.mem_add]
    refine Or.inl (Or.inl (Or.inl (Multiset.mem_map.2 ⟨a - 1, Multiset.mem_range.2 (by omega), ?_⟩)))
    rw [Nat.sub_add_cancel ha1]
  · have e0 : (β 0).map (· + 1)
        = M.map (· + 1) + (([2, 2, 3, 4, p + 1, p + 1] : List ℝ) : Multiset ℝ) := by
      simp only [β, Multiset.map_add, chainT, Matrix.cons_val, Multiset.map_coe, List.map_cons,
        List.map_nil]
      norm_num
    rw [e6, e0, Multiset.countP_add, Multiset.countP_add]
    refine Nat.add_le_add_left (countP_le_of_forall₂ y ?_) _
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end NaturalDescents

#print axioms NaturalDescents.chain_box
