import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1763 : run (boxS T true true) 60 9142272 6488064 294912 589824 8192 16384 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1764 : run (boxS T true true) 60 7667712 7667712 589824 589824 8192 16384 0x241e0241c2108790107810708421e7041e0107810724041e041c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1765 : run (boxS T true true) 60 7372800 8847360 294912 589824 8192 16384 0x10327041e0070e41304e041c1079c0904c13810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
