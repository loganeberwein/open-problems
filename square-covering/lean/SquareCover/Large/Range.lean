/-
  Gluing boxes into ranges.
-/
import SquareCover.Large.Sound

namespace SquareCover.Large

/-- `Ineq` for every square with parameters in the product of three intervals (units `2⁻³²`). -/
def Range (kc : Bool) (t0 t1 x0 x1 y0 y1 : Int) : Prop :=
  ∀ τ X Y : ℝ, (t0:ℝ) ≤ τ * 4294967296 → τ * 4294967296 ≤ t1 →
    (x0:ℝ) ≤ X * 4294967296 → X * 4294967296 ≤ x1 →
    (y0:ℝ) ≤ Y * 4294967296 → Y * 4294967296 ≤ y1 → Ineq kc (X, Y) (cof τ) (sof τ)

theorem Range.of_good {kc : Bool} {t x y dt dx dy : Int} (h : Good kc t x y dt dx dy) :
    Range kc (t - dt) (t + dt) (x - dx) (x + dx) (y - dy) (y + dy) := by
  intro τ X Y a b c d e f
  push_cast at a b c d e f
  refine h τ X Y ?_ ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith

theorem Range.merge_y {kc : Bool} {t0 t1 x0 x1 y0 y1 y2 : Int}
    (h : Range kc t0 t1 x0 x1 y0 y1) (k : Range kc t0 t1 x0 x1 y1 y2) :
    Range kc t0 t1 x0 x1 y0 y2 := by
  intro τ X Y a b c d e f
  rcases le_total (Y * 4294967296) (y1:ℝ) with g | g
  · exact h τ X Y a b c d e g
  · exact k τ X Y a b c d g f

theorem Range.merge_x {kc : Bool} {t0 t1 x0 x1 x2 y0 y1 : Int}
    (h : Range kc t0 t1 x0 x1 y0 y1) (k : Range kc t0 t1 x1 x2 y0 y1) :
    Range kc t0 t1 x0 x2 y0 y1 := by
  intro τ X Y a b c d e f
  rcases le_total (X * 4294967296) (x1:ℝ) with g | g
  · exact h τ X Y a b c g e f
  · exact k τ X Y a b g d e f

theorem Range.merge_t {kc : Bool} {t0 t1 t2 x0 x1 y0 y1 : Int}
    (h : Range kc t0 t1 x0 x1 y0 y1) (k : Range kc t1 t2 x0 x1 y0 y1) :
    Range kc t0 t2 x0 x1 y0 y1 := by
  intro τ X Y a b c d e f
  rcases le_total (τ * 4294967296) (t1:ℝ) with g | g
  · exact h τ X Y a g c d e f
  · exact k τ X Y g b c d e f

end SquareCover.Large
