import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3732 : run (boxR T) 60 393216 917504 131072 131072 286720 294912 0x30e0c390c827041e0c80724209c0907908243209c108278320c90827024209e704c38130e4070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3733 : run (boxR T) 60 655360 131072 131072 131072 286720 294912 0x107041e041c107904c38130e704c38130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
