import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p622 : run (boxS T true false) 60 4866048 2883584 147456 262144 0 8192 0x30e041c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p623 : run (boxS T true false) 60 5160960 2883584 147456 262144 0 8192 0x10704e0832409c09390704e0c3830e4320c9c320c9380704e00e40c9c0902790c8093270c84e40c9c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p624 : run (boxS T true false) 60 5455872 2359296 147456 262144 0 8192 0x30e041c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p625 : run (boxS T true false) 60 5750784 2228224 147456 131072 0 8192 0x30e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p626 : run (boxS T true false) 60 5677056 2490368 73728 131072 0 4096 0x320c9320c907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
