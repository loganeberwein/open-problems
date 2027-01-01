import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3067 : run (boxR T) 60 655360 131072 131072 131072 212992 221184 0x870409e04c21082790824209c1078210827041e7041c078090704e40701e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3068 : run (boxR T) 60 655360 393216 131072 131072 212992 221184 0x209007830e701c1078304e410704e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3069 : run (boxR T) 60 851968 131072 65536 131072 212992 221184 0x10327009e0c8241c139041c078327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3070 : run (boxR T) 60 983040 65536 65536 65536 212992 221184 0x2090870c824e041c2093904c813270841e04c138304e4320c9c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
