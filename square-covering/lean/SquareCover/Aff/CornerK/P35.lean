import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p100 : run (boxS T true false) 60 4423680 786432 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p101 : run (boxS T true false) 60 294912 524288 294912 524288 8192 16384 0x10c3830e70430e0c39e0c3830e41304e04c139c0700e1e0c0790380e4c30e0c39380e03930c3830e4e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p102 : run (boxS T true false) 60 884736 524288 294912 524288 8192 16384 0x10c3830e70430e0c39e0c3830e41304e04c139c30e0c3904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
