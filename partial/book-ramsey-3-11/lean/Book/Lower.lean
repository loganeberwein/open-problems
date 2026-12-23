/- Lower bound: the red graph "two of the 27 lines on a cubic surface meet". -/
import Book.Statement

namespace Book

/-- Row `i` of the adjacency matrix as a bit mask (same data as `witness/red_adjacency_27.txt`). -/
def rows : List Nat := [130944, 1974080, 14823104, 52710848, 88640448, 110168000, 127038, 1970237, 14819387, 52707383, 88637487, 110166047, 132120771, 119275845, 81396297, 45483089, 23988321, 117555590, 79798922, 44131474, 23128226, 68784908, 34952468, 17619236, 9647640, 4897320, 2522160]

def G27 (i j : Fin 27) : Bool := (rows.getD i.val 0).testBit j.val

theorem G27_good : (∀ u v, G27 u v = G27 v u) ∧ (∀ u, G27 u u = false) ∧
    (∀ u v, G27 u v = true → common G27 true u v < 3) ∧
    (∀ u v, u ≠ v → G27 u v = false → common G27 false u v < 11) := by
  decide +kernel

theorem not_arrows_27 : ¬ Arrows 27 := by
  intro h
  obtain ⟨hs, hi, hr, hb⟩ := G27_good
  rcases h G27 hs hi with ⟨u, v, _, hc, hk⟩ | ⟨u, v, hne, hc, hk⟩
  · exact Nat.not_lt.2 hk (hr u v hc)
  · exact Nat.not_lt.2 hk (hb u v hne hc)

end Book
