import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3037 : run (boxR T) 60 1310720 262144 262144 262144 204800 212992 0x20c3901c38270830e430e039e084209c209087b0830e430e09c20c390c380e782090870c380e40209e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3038 : run (boxR T) 60 1310720 786432 262144 262144 204800 212992 0x701e041c1027b041c10780908270409ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3039 : run (boxR T) 60 1703936 262144 131072 262144 204800 212992 0x30e01c3904c1380e7080701e4107041e0c39e0c382430e0c39c30e090c827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
