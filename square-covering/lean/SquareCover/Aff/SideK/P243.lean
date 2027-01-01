import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p700 : run (boxS T true true) 60 2949120 1179648 589824 1179648 16384 24576 0x70e041c107b0c8070ee041c1078108327041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p701 : run (boxS T true true) 60 3833856 589824 294912 589824 16384 24576 0x107041e030e0c39c0c832780c3870321e4107041e04c1381304e41c320c9079c070e01c390130e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
