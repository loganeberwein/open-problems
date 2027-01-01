import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2969 : run (boxR T) 60 720896 1245184 65536 65536 188416 196608 0x30e0c39070c38301e42039e0c07800e700e0c39e42039c00e70320c9e030e0c9c0790c800e4e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2970 : run (boxR T) 60 655360 1441792 131072 131072 188416 196608 0x301e01c07901c1027810270421e7041c07830e421087041e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
