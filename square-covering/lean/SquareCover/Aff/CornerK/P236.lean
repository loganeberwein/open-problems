import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p637 : run (boxS T true false) 60 5824512 2752512 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79041c10830e7830e0c390c3830e70c3830e4301e0c0279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p638 : run (boxS T true false) 60 5750784 2752512 147456 131072 4096 8192 0x30e0c390c383041e70c380704039e40704e040c9c0c90279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
