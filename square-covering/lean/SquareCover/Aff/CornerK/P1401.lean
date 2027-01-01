import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3744 : run (boxR T) 60 917504 655360 131072 131072 286720 294912 0x107041e01c1079041c10781070241e7041c1082782090704209e420908270380e430e0c39e04209c0e0390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3745 : run (boxR T) 60 917504 917504 131072 131072 286720 294912 0x2090c1078301e701c209082783080e4209e41070241e0824209c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
