import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2300 : run (boxR T) 60 917504 1835008 131072 262144 106496 114688 0x1301e04c900e41c0c39078030e700c39e701c078240c3907030e41e00c39c030e79e081304e41c204c13900787b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2301 : run (boxR T) 60 1310720 1310720 262144 262144 106496 114688 0x107041e0430e1c1087b080e4209c20907820902704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2302 : run (boxR T) 60 1179648 1703936 131072 131072 106496 114688 0x3082421e04c304e010790790c13804e704c802409c90704e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
