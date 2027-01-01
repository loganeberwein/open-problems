import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2900 : run (boxR T) 60 917504 393216 131072 131072 180224 188416 0x30e0c10790383041e70241c0e0c3908327820908270824209e4209027082409e082420c9c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2901 : run (boxR T) 60 589824 655360 65536 131072 180224 188416 0x20907080e41e03830e4c30e0c39390c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
