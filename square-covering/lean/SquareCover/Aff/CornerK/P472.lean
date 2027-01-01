import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1259 : run (boxS T true true) 60 3981312 8404992 147456 147456 0 4096 0x90272041c079083241c13830e04c139070c381304e4e700701e41304e0c381304e4c30e04c13939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1260 : run (boxS T true true) 60 3981312 8404992 147456 147456 4096 8192 0x2041c10790107809304e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1261 : run (boxS T true true) 60 3981312 8699904 147456 147456 0 8192 0x132041c10790c8107041e7041e02409c810724090272041c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1262 : run (boxS T true true) 60 3686400 9142272 147456 294912 0 8192 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
