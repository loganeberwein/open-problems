import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4705 : run (boxR T) 60 655360 262144 131072 262144 360448 368640 0x10704209e02409c09082790c09383084e702409c20c93820390c82700e41e41304e04c139e0824209c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4706 : run (boxR T) 60 917504 262144 131072 262144 360448 368640 0x320c908270c38304e40e0c39e080e430e0c39c30e0c390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
