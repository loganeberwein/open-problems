import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4976 : run (boxR T) 60 655360 262144 131072 262144 385024 393216 0x30e0c90421c078070e70c3830e430e0c9e08421c107830e4107041e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4977 : run (boxR T) 60 917504 131072 131072 131072 385024 393216 0x301e0c090279021c1078107024209e7024209c210c8278107041e42039080e70c8243209e08421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
