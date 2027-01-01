import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p838 : run (boxS T true true) 60 3244032 8847360 294912 589824 16384 24576 0x1c0790107041e700701e4041c1079e0107041e430e041c1079c041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p839 : run (boxS T true true) 60 3686400 7372800 147456 294912 16384 24576 0x209082708421e041c107810724107041e041c9c107908242039c210878107041e041c9041c107810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
