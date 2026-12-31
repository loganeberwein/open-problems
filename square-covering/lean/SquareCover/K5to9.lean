import SquareCover.Lines.K5Roots
import SquareCover.Lines.K6789Roots

/-! `S(k² + 3) = k` for `k = 5, …, 9`: the bound `no_cover_k` together with the `k × k` grid. -/

namespace SquareCover

theorem isGreatest_of_no_cover {N k : ℕ} (hk : 0 < k) (hN : k * k ≤ N)
    (h : ∀ L : ℝ, (k : ℝ) < L → ¬ Covers N (box L)) :
    IsGreatest {L : ℝ | Covers N (box L)} k := by
  refine ⟨?_, fun L hL => le_of_not_gt fun hlt => h L hlt hL⟩
  obtain ⟨P, hP⟩ := covers_grid k hk
  refine ⟨fun i => if h : i.val < k * k then P ⟨i.val, h⟩ else ⟨(0, 0), 1, 0, by norm_num⟩,
    fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hP hp)
  refine Set.mem_iUnion.2 ⟨⟨i.val, lt_of_lt_of_le i.isLt hN⟩, ?_⟩
  have h : i.val < k * k := i.isLt
  simpa [h] using hi

theorem S28 : IsGreatest {L : ℝ | Covers 28 (box L)} ((5 : ℕ) : ℝ) :=
  isGreatest_of_no_cover (by norm_num) (by norm_num) fun _ h => Lines.K5.no_cover_5 h

theorem S39 : IsGreatest {L : ℝ | Covers 39 (box L)} ((6 : ℕ) : ℝ) :=
  isGreatest_of_no_cover (by norm_num) (by norm_num) fun _ h => Lines.K6789.no_cover_6 h

theorem S52 : IsGreatest {L : ℝ | Covers 52 (box L)} ((7 : ℕ) : ℝ) :=
  isGreatest_of_no_cover (by norm_num) (by norm_num) fun _ h => Lines.K6789.no_cover_7 h

theorem S67 : IsGreatest {L : ℝ | Covers 67 (box L)} ((8 : ℕ) : ℝ) :=
  isGreatest_of_no_cover (by norm_num) (by norm_num) fun _ h => Lines.K6789.no_cover_8 h

theorem S84 : IsGreatest {L : ℝ | Covers 84 (box L)} ((9 : ℕ) : ℝ) :=
  isGreatest_of_no_cover (by norm_num) (by norm_num) fun _ h => Lines.K6789.no_cover_9 h

end SquareCover
