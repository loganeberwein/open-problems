import SquareCover.Sound.AffModels
import SquareCover.Sound.AffFast
import SquareCover.Aff.Corner
import SquareCover.Aff.Side

/-! The packed tables belong to the models (kernel computation, about three minutes). -/

namespace SquareCover.Sound

theorem corner_size : sizeA Aff.Corner.T = true := by decide +kernel
theorem side_size : sizeA Aff.Side.T = true := by decide +kernel
set_option maxRecDepth 100000
theorem corner_tab0 : part (tst cornerN 10000 451307110) 0 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab1 : part (tst cornerN 10000 451307110) 1 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab2 : part (tst cornerN 10000 451307110) 2 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab3 : part (tst cornerN 10000 451307110) 3 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab4 : part (tst cornerN 10000 451307110) 4 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab5 : part (tst cornerN 10000 451307110) 5 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab6 : part (tst cornerN 10000 451307110) 6 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab7 : part (tst cornerN 10000 451307110) 7 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab8 : part (tst cornerN 10000 451307110) 8 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab9 : part (tst cornerN 10000 451307110) 9 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab10 : part (tst cornerN 10000 451307110) 10 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab11 : part (tst cornerN 10000 451307110) 11 (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true := by decide +kernel
theorem corner_tab : ∀ m < 12, part (tst cornerN 10000 451307110) m (tabs8 Aff.Corner.T) Aff.Corner.T.cells = true
  | 0, _ => corner_tab0
  | 1, _ => corner_tab1
  | 2, _ => corner_tab2
  | 3, _ => corner_tab3
  | 4, _ => corner_tab4
  | 5, _ => corner_tab5
  | 6, _ => corner_tab6
  | 7, _ => corner_tab7
  | 8, _ => corner_tab8
  | 9, _ => corner_tab9
  | 10, _ => corner_tab10
  | 11, _ => corner_tab11
  | n + 12, h => absurd h (by omega)
theorem side_tab0 : part (tst sideN 10000 0) 0 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab1 : part (tst sideN 10000 0) 1 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab2 : part (tst sideN 10000 0) 2 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab3 : part (tst sideN 10000 0) 3 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab4 : part (tst sideN 10000 0) 4 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab5 : part (tst sideN 10000 0) 5 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab6 : part (tst sideN 10000 0) 6 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab7 : part (tst sideN 10000 0) 7 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab8 : part (tst sideN 10000 0) 8 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab9 : part (tst sideN 10000 0) 9 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab10 : part (tst sideN 10000 0) 10 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab11 : part (tst sideN 10000 0) 11 (tabs8 Aff.Side.T) Aff.Side.T.cells = true := by decide +kernel
theorem side_tab : ∀ m < 12, part (tst sideN 10000 0) m (tabs8 Aff.Side.T) Aff.Side.T.cells = true
  | 0, _ => side_tab0
  | 1, _ => side_tab1
  | 2, _ => side_tab2
  | 3, _ => side_tab3
  | 4, _ => side_tab4
  | 5, _ => side_tab5
  | 6, _ => side_tab6
  | 7, _ => side_tab7
  | 8, _ => side_tab8
  | 9, _ => side_tab9
  | 10, _ => side_tab10
  | 11, _ => side_tab11
  | n + 12, h => absurd h (by omega)

/-- **The tables of the corner.** -/
theorem corner_pack : PackAff Aff.Corner.T cornerM.wins 10000 451307110 (lamOf Aff.Corner.T 10000 451307110) :=
  pack_aff cornerN_rep corner_size (tab_of_walk corner_tab)

/-- **The tables of the side.** -/
theorem side_pack : PackAff Aff.Side.T sideM.wins 10000 0 (lamOf Aff.Side.T 10000 0) := pack_aff sideN_rep side_size (tab_of_walk side_tab)

end SquareCover.Sound
