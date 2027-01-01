import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2191 : run (boxR T) 60 1441792 917504 131072 131072 90112 98304 0x30e010272402409c9c904c1380720c830e413208421c10279c079080c390270e701e7082430e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2192 : run (boxR T) 60 1703936 262144 131072 262144 90112 98304 0x93024e084c213930824c13830e421e0c07830e4c08700c9e01c03879087b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
