import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3436 : run (boxR T) 60 983040 393216 65536 131072 262144 270336 0x30380e40e039e0c0380e790824209c320c3903830e7808270c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3437 : run (boxR T) 60 589824 655360 65536 131072 262144 270336 0x320c9082708241e0c3830e4209c20908279041c13820907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3438 : run (boxR T) 60 720896 589824 65536 65536 262144 270336 0x1072041c9082708241e02409c3820908270e4209c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
