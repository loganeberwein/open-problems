import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p55 : run (boxS T false false) 60 1572864 524288 524288 524288 32768 40960 0x2090c380701e7082430e01c079e3082430e01c079c2090c380701e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p56 : run (boxS T false false) 60 1572864 524288 524288 524288 40960 49152 0x30e0901304e70c382404c139e30c382404c139c30e0901304e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p57 : run (boxS T false false) 60 1572864 524288 524288 524288 49152 57344 0x30e01c07930c380701e4e30c380701e4c304e01c07938e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p58 : run (boxS T false false) 60 1572864 524288 524288 524288 57344 65536 0x4c139301304e4e301304e4c04c13938e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
