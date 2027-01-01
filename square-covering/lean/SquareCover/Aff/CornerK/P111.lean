import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p300 : run (boxS T true false) 60 589824 3670016 589824 524288 49152 57344 0x30e0c39c0c0380e78300e039e7b0030e0c39c380c390c3830e70324e7030e04c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p301 : run (boxS T true false) 60 1769472 3670016 589824 524288 49152 57344 0x30e0c39c0c3830e7b00c07830e70070e04c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p302 : run (boxS T true false) 60 2949120 3670016 589824 524288 49152 57344 0x30e04c139c0c3830e7b00c3830e7030e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
