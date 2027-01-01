import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p482 : run (boxS T true false) 60 7225344 1179648 147456 131072 4096 8192 0x30e0c0790c3810270241e70c3810270241e430e04c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p483 : run (boxS T true false) 60 7151616 1441792 73728 131072 0 4096 0x30e030e40c39c0c39030e790c102780c39030e7030e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p484 : run (boxS T true false) 60 7299072 1441792 73728 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p485 : run (boxS T true false) 60 7225344 1441792 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
