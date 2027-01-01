import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3730 : run (boxR T) 60 131072 786432 131072 262144 286720 294912 0x320c90c3830e70078041e4304e0c139e01c38070e4130e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3731 : run (boxR T) 60 393216 655360 131072 131072 286720 294912 0x210708241e041c1079041c1078107041e7041c107813041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
