import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4986 : run (boxR T) 60 1179648 262144 131072 262144 385024 393216 0x30e0c390c3830e70c3830e430e0c39e0824209c08278210827021e4304e04c09079c30e0c390241c082782090270209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4987 : run (boxR T) 60 1441792 131072 131072 131072 385024 393216 0x30e0c39080e7024c2093820930824209e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4988 : run (boxR T) 60 1376256 393216 65536 131072 385024 393216 0x70e0c390c840e0c39c0c832780c3830e70e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
