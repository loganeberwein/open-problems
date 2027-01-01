import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3073 : run (boxR T) 60 655360 786432 131072 262144 212992 221184 0x1e0c107901c108783041e704209c107809027041e430e0c1079e0421c381070e4209320824c39c30e0c390c078301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3074 : run (boxR T) 60 917504 786432 131072 262144 212992 221184 0x2090827038324209e0824209c209010878041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
