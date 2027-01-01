import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1641 : run (boxS T true true) 60 8847360 589824 589824 589824 49152 57344 0x107041e04c1381304e41c1304e04c107907b041c0907813041e04209c1079070c3830e41ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1642 : run (boxS T true true) 60 8847360 1769472 589824 589824 49152 57344 0x107041e0c38430e0c39c10c3830e7b041c107810c3830e7041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
