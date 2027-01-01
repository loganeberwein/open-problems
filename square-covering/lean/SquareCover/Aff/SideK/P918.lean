import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2657 : run (boxR T) 60 262144 786432 262144 262144 376832 385024 0x300e039e0380e4304e0c139c30e0c39084c3830e7b03830e430e0c39c30e0c9380c870ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2658 : run (boxR T) 60 786432 524288 262144 524288 376832 385024 0x3210c87041e0841c3b041c07813082409ee04c38301ec08270824320c9e084c13bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
