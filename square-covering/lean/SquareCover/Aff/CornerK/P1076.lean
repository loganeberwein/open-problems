import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2884 : run (boxR T) 60 917504 1441792 131072 131072 172032 180224 0x30e0c9030e0c39c0c07807278009c08780c87270e70c82430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2885 : run (boxR T) 60 786432 1835008 262144 262144 172032 180224 0x1070e0c3904c383270c82421e0c3832430e09c21087b041c13810701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2886 : run (boxR T) 60 1179648 1179648 131072 131072 172032 180224 0x30e0c390c8070e70c3830038304e4e41e40e009c09083009e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
