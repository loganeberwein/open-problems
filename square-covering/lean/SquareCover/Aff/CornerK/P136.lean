import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p360 : run (boxS T true false) 60 8478720 917504 73728 131072 0 4096 0x10700e4039e030e40c39c0e0c3903830e79041c03900e780c39030e703830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p361 : run (boxS T true false) 60 8404992 917504 147456 131072 4096 8192 0x30e0c10790c383041e70c38090270e430e02409c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p362 : run (boxS T true false) 60 8626176 655360 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
