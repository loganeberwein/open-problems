import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4128 : run (boxR T) 60 1769472 65536 65536 65536 315392 319488 0x20c390708324209e0c3830e40e0c39c3210c830e79041c1381070241e70209c0781083270e409304e08241c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4129 : run (boxR T) 60 1769472 196608 65536 65536 311296 319488 0x30e01c3904321c38107041e70c832430e0c39e01c07830e4107041e041c1079c30e0c3901c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
