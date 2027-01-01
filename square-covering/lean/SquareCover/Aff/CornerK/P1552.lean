import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4121 : run (boxR T) 60 917504 917504 131072 131072 311296 319488 0x1070e041c10790c3830e701c38070e41070824209e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4122 : run (boxR T) 60 1179648 262144 131072 262144 311296 319488 0xe0c3908270c078301e4304e0c139e0824320c9c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4123 : run (boxR T) 60 1441792 262144 131072 262144 311296 319488 0x320c90c38070e7080e420c9e041c3810701e4107041e024209c1079c320c390c38070e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
