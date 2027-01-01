import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4475 : run (boxR T) 60 655360 1310720 131072 262144 335872 344064 0x107041e041c10790c38304e7041c1078107041e430e04c139e0c3830e430e0c39c30e0c390c078301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4476 : run (boxR T) 60 917504 1310720 131072 262144 335872 344064 0x1304209e0c0879041c107807041e70824209c2090782090827082409e430e0824c39e04c381070e4209c30e0c3903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
