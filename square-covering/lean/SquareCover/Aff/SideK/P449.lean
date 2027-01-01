import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1299 : run (boxS T true true) 60 6782976 4128768 294912 589824 24576 32768 0x107041e041c107904c13813041e7041c1078107041e41304e041c1079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1300 : run (boxS T true true) 60 7372800 589824 294912 589824 24576 32768 0x10c3830e70430e0c39e01304e41304e024c0939c04c13904c13809030e70240e0c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1301 : run (boxS T true true) 60 7962624 589824 294912 589824 24576 32768 0x10c3830e70430e0c39e01304e41304e04c139c04c13904c138093024e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
