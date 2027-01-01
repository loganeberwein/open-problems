import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p440 : run (boxS T true false) 60 7225344 786432 147456 262144 32768 40960 0x82704320c9e0209c0c832790320c9c138324c138320c90c387030e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p441 : run (boxS T true false) 60 7520256 786432 147456 262144 32768 40960 0x320c90c0209e039380c13802700c39e70380e40e130e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p442 : run (boxS T true false) 60 7962624 524288 294912 524288 32768 40960 0x20c390c3830e7082430e0c079e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
