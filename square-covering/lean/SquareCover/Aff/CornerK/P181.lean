import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p486 : run (boxS T true false) 60 7520256 1179648 147456 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e70c380c39030e7030e40c39e4301e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p487 : run (boxS T true false) 60 7520256 1179648 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
