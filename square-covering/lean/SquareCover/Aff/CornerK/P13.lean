import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p33 : run (boxS T false false) 60 262144 1572864 262144 524288 16384 24576 0x10702409e0c2039080e79041c0902783080e42039e72041c0902783080e42039e410702409e0c2039080e79cb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p34 : run (boxS T false false) 60 786432 1572864 262144 524288 16384 24576 0x1070c380e430e039e041c30e0390c380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p35 : run (boxS T false false) 60 262144 1572864 262144 524288 24576 32768 0x9027208421c902409c82108727202409c8210872409027208421c9cb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
