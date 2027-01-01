import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2294 : run (boxR T) 60 262144 1835008 262144 262144 106496 114688 0x2104c3807270108278041e43024e0209030e79e03241c2090827b04c832430e1c0c3878107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2295 : run (boxR T) 60 786432 1310720 262144 262144 106496 114688 0x13084209e01c30e0390c380701e7b08324209c13830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2296 : run (boxR T) 60 655360 1703936 131072 131072 106496 114688 0x20390827083241e00e1c13201c0939081327904c821027024e70830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
