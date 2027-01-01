import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5121 : run (boxR T) 60 131072 131072 131072 131072 401408 409600 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5122 : run (boxR T) 60 65536 393216 65536 131072 401408 409600 0x13041e0c390c382708241c20907813084e43209e08241c30e0c390827904c13830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5123 : run (boxR T) 60 196608 393216 65536 131072 401408 409600 0x30e090870c1380e4209e04c21079041c1078304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
