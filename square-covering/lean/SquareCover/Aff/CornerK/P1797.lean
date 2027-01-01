import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4757 : run (boxR T) 60 1245184 1245184 65536 65536 360448 368640 0x320c390708241e082421c0939041c107830e70841c1381304e430e0c39e0841c21078304e430e0c39c30e0c390c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4758 : run (boxR T) 60 1114112 1376256 65536 65536 360448 364544 0x20c908327024209e0c380e4209c320c9079041c138130e7041c1078209070841e41304e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
