import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1516 : run (boxS T true true) 60 8552448 294912 294912 294912 8192 16384 0x107041e041c1079041c10780e0c39070c3830e41e704209c10781087041e410827041e0c3830e421c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1517 : run (boxS T true true) 60 8552448 884736 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
