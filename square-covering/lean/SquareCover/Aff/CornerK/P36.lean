import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p103 : run (boxS T true false) 60 1474560 524288 294912 524288 8192 16384 0x10c3830e70430e0c39e0c3830e41304e04c139c30e0c3904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p104 : run (boxS T true false) 60 2064384 524288 294912 524288 8192 16384 0x10c3830e70430e0c39e0c3830e41304e04c139c30e0c3904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p105 : run (boxS T true false) 60 2654208 524288 294912 524288 8192 16384 0x10830e7040e0c39e0c3830e41304e04c139c30e0c3904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
