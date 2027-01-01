import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p70 : run (boxS T true false) 60 3686400 917504 147456 131072 32768 40960 0x7801e70c380e430e0c39e001e0079c0e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p71 : run (boxS T true false) 60 3981312 786432 147456 262144 32768 40960 0x10c384c030e039e00380e79380c380701e700380e7840e130c3830e4e00c139c30e0c3903279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p72 : run (boxS T true false) 60 4423680 524288 294912 524288 32768 40960 0x10c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
