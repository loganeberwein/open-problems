import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2708 : run (boxR T) 60 262144 1310720 262144 262144 417792 425984 0x107083041e420c1079e040e039c20c1079080e7b0c3832430e0c9c21087830e0c90c3832708421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2709 : run (boxR T) 60 262144 1835008 262144 262144 417792 425984 0x300e4039e01c20079083041e7b0c82430e0c9c07830e0c90c3832708421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2710 : run (boxR T) 60 786432 1572864 262144 524288 417792 425984 0x20cb02e0c138c070e04c2090827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
