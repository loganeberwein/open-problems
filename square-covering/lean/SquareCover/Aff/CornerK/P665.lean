import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1772 : run (boxS T true true) 60 8552448 7667712 294912 589824 8192 16384 0x13041e041c10790c138107041e7041c81070e41072041c9e0c38107041e40e041c1079c1072041c9041c810727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1773 : run (boxS T true true) 60 9142272 7667712 294912 589824 8192 16384 0xe041c107908107041e70c38107041e430e041c1079e0107041e4041c1079c0e041c107908107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
