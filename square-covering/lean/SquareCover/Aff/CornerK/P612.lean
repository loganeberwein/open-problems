import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1645 : run (boxS T true true) 60 8552448 4128768 294912 589824 49152 57344 0x130e04c39070824e0c380701e41c1079041c381070e704c38130e41e041c810724132041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1646 : run (boxS T true true) 60 9142272 3833856 294912 294912 49152 57344 0x1304e04c1390380e7041c1078107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1647 : run (boxS T true true) 60 8994816 4423680 147456 294912 49152 57344 0x4c1390704c1381304e41e0c3830e41c30e0c39079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
