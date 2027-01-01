import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1659 : run (boxS T true true) 60 9142272 3833856 294912 294912 57344 65536 0x1304e04c1390380e7041c1078107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1660 : run (boxS T true true) 60 9142272 4423680 294912 294912 57344 65536 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1661 : run (boxS T true true) 60 5013504 5308416 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
