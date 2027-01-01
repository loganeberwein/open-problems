import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p864 : run (boxS T true true) 60 589824 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p865 : run (boxS T true true) 60 1769472 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p866 : run (boxS T true true) 60 2654208 5308416 294912 589824 24576 32768 0xc39030e7030e40c39e0107041e430e041c1079c041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
