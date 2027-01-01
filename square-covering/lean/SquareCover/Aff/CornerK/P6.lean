import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p13 : run (boxS T false false) 60 786432 262144 262144 262144 8192 16384 0x8270209e01c0790c3830e4c30e0c393830e0930c3824e70209c082780701e430e0c3930c3830e4e0c3824c30e0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p14 : run (boxS T false false) 60 786432 786432 262144 262144 8192 16384 0x108270380e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p15 : run (boxS T false false) 60 262144 524288 262144 524288 16384 24576 0x10702409e0c2039080e79041c0902783080e42039e720409c09032780827080e42039e4cb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
