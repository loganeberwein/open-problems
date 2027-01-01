import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1589 : run (boxS T true true) 60 9142272 294912 294912 294912 24576 32768 0x3041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1590 : run (boxS T true true) 60 9142272 884736 294912 294912 24576 32768 0xe01c07904c1078107041e70c38107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1591 : run (boxS T true true) 60 8847360 1769472 589824 589824 24576 32768 0x1070409e02420c39c0c390830e7b0409c102780c390830e70830e430e01c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
