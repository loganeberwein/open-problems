import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4895 : run (boxR T) 60 1441792 393216 131072 131072 376832 385024 0x1070e01c390c3830e4209c3210380e7830e0c90827030e0c9e70c3830e40c83270e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4896 : run (boxR T) 60 1179648 655360 131072 131072 376832 385024 0x30e0c09079038304e70c10278209080e7038324209e4130241e0241c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
