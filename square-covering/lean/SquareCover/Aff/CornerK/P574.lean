import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1538 : run (boxS T true true) 60 8994816 4423680 147456 294912 8192 16384 0x107041e00c39c030e790c3841c210780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1539 : run (boxS T true true) 60 9289728 4423680 147456 294912 8192 16384 0x107041e00c39c030e790c3841c30e10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1540 : run (boxS T true true) 60 5013504 589824 294912 589824 16384 24576 0x107041e0c38070e430e041c079c30e0c390c380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
