import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1948 : run (boxR T) 60 983040 655360 65536 131072 65536 73728 0x20908270801e4107201079e0421c209007827903824209c132041c90327820908270107801e404e0139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1949 : run (boxR T) 60 917504 917504 131072 131072 65536 73728 0x421e041c39020908278107021e702409c804e01390827013241e413208243201079c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
