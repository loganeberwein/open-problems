import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p772 : run (boxS T true true) 60 589824 3538944 589824 1179648 49152 57344 0x107041e041c107b041c10082780209e781070209082780824209e408241e0209079ee038c308241e03bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p773 : run (boxS T true true) 60 1769472 3538944 589824 1179648 49152 57344 0x107041e041c107b041c1078107041ee0c3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
