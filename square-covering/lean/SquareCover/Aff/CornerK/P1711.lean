import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4525 : run (boxR T) 60 655360 917504 131072 131072 344064 352256 0x30e0c07901c107810704209e701c10781070409e41082708240e039e0824209c2090c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4526 : run (boxR T) 60 917504 655360 131072 131072 344064 352256 0x107041e04c10790c38304e70209c1087809082704209e4209303830e42039e082409c30e0c390380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4527 : run (boxR T) 60 917504 917504 131072 131072 344064 352256 0x30e0c390c3830e70c3830e430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
