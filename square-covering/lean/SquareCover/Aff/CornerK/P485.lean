import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1292 : run (boxS T true true) 60 3981312 8404992 147456 147456 8192 16384 0x2132041c908270380e4209e041c81072420c39c30e090c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1293 : run (boxS T true true) 60 3981312 8699904 147456 147456 8192 16384 0x1072041c9041c8107270824209e041c8107241072041c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1294 : run (boxS T true true) 60 3686400 9142272 147456 294912 8192 16384 0x209082721082421c87 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1295 : run (boxS T true true) 60 3981312 8994816 147456 147456 8192 16384 0x1072041c9041c8107270824209e041c8107241072041c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
