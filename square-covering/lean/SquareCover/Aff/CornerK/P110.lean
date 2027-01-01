import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p297 : run (boxS T true false) 60 2949120 3670016 589824 524288 40960 49152 0xc387021e430e0c39c01c0790c38327b001c0790c3870070e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p298 : run (boxS T true false) 60 3833856 3670016 294912 524288 40960 49152 0xc387030e1e41304e04c39c030e1c0c387904c13830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p299 : run (boxS T true false) 60 4423680 3670016 294912 524288 40960 49152 0xc078301e7030e0c39e4107024e041c20939070c841e041c2093807241c139c030e0c9c0c3879041c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
