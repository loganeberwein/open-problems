import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p26 : run (boxS T false false) 60 1572864 524288 524288 524288 49152 57344 0x30e0c3930c3830e4e30c3830e4c30e01c07938e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p27 : run (boxS T false false) 60 1572864 524288 524288 524288 57344 65536 0xc393030e4e3030e4c04c13938e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p28 : run (boxS T false false) 60 1572864 1572864 524288 524288 16384 24576 0xb02e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p29 : run (boxS T false false) 60 1572864 1572864 524288 524288 24576 32768 0xb082e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p30 : run (boxS T false false) 60 1572864 1572864 524288 524288 32768 40960 0xc3b03830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p31 : run (boxS T false false) 60 1572864 1572864 524288 524288 40960 49152 0xc3b03830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p32 : run (boxS T false false) 60 1572864 1572864 524288 524288 49152 57344 0x1c07b010780701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p33 : run (boxS T false false) 60 1572864 1572864 524288 524288 57344 65536 0x20209c0827b0c2108780c382708430e09ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
