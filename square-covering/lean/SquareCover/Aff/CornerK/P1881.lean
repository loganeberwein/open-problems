import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4970 : run (boxR T) 60 131072 655360 131072 131072 385024 393216 0x21304e04c39041c07830e704c107830e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4971 : run (boxR T) 60 65536 917504 65536 131072 385024 393216 0x20390c3830e703830e4321e03830e4070e0c139c30e0c9082790c8132421c2090827821070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4972 : run (boxR T) 60 196608 917504 65536 131072 385024 393216 0x70039e0409c103830e7900e4304e09c301e01c1079024c83278209070c38241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
