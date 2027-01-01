import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p266 : run (boxS T true false) 60 4276224 3932160 147456 262144 8192 16384 0xc078301e700270e0c39e0093041e0824c1079c04c38130e7901c1380704e41c1383204c9304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p267 : run (boxS T true false) 60 4571136 3932160 147456 262144 8192 16384 0xc380e7030e0c079e0039c0c13830824e790c3830e430e0c39c0e0c390c3830e7830e0c390c3830e70c3830e430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
