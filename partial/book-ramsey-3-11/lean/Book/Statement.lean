/- The statement being proved. This file does not depend on the encoding. -/
namespace Book

/-- Number of common neighbours, in colour `c`, of `u` and `v` (`true` = red). -/
def common {n : Nat} (G : Fin n → Fin n → Bool) (c : Bool) (u v : Fin n) : Nat :=
  (List.finRange n).countP fun w => w != u && w != v && (G u w == c) && (G v w == c)

/-- There is a book with `k` pages in colour `c`: `k` triangles on one common edge. -/
def HasBook {n : Nat} (G : Fin n → Fin n → Bool) (c : Bool) (k : Nat) : Prop :=
  ∃ u v, u ≠ v ∧ G u v = c ∧ k ≤ common G c u v

/-- Every red/blue colouring of `K_N` has a red `B₃` or a blue `B₁₁`. -/
def Arrows (N : Nat) : Prop :=
  ∀ G : Fin N → Fin N → Bool, (∀ u v, G u v = G v u) → (∀ u, G u u = false) →
    HasBook G true 3 ∨ HasBook G false 11

end Book
