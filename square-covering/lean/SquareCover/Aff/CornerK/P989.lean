import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2648 : run (boxR T) 60 917504 1835008 131072 262144 139264 147456 0x2090827082409e0c38027009e410c3870430e1e0c3841c30e139c32009c0790421c1087830e130c384e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2649 : run (boxR T) 60 1114112 1179648 65536 131072 139264 147456 0xc38327021e01c390138130e4c30e0c393830e0c39070c383241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
