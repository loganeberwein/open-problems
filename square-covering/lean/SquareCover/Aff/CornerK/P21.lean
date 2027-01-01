import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p59 : run (boxS T false false) 60 1572864 1572864 524288 524288 0 8192 0xb03830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p60 : run (boxS T false false) 60 1572864 1572864 524288 524288 8192 16384 0xb0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p61 : run (boxS T false false) 60 1572864 1572864 524288 524288 16384 24576 0xb0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p62 : run (boxS T false false) 60 1572864 1572864 524288 524288 24576 32768 0x20c3b0c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p63 : run (boxS T false false) 60 1572864 1572864 524288 524288 32768 40960 0xe01c07b0c107807041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p64 : run (boxS T false false) 60 1572864 1572864 524288 524288 40960 49152 0xe021c087b0c21087808708421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p65 : run (boxS T false false) 60 1572864 1572864 524288 524288 49152 57344 0x30e04209c10827b041c0e0390380e78108270380e40e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
