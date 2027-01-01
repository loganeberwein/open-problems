import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p322 : run (boxS T true false) 60 7520256 655360 147456 131072 0 8192 0x30e041c139070e0c830e420c9c20c93830e041c1390c83270c84e41c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p323 : run (boxS T true false) 60 7446528 917504 73728 131072 0 4096 0x380e70380e4320c39e030e430e0c079c30e0c0790c3810704e790c830e420c9c213830e041c13930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
