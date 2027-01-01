import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p358 : run (boxS T true false) 60 8994816 1835008 147456 262144 16384 24576 0x107041e0c3830e40e0c39c30e0c390c3830e79041c107820c39030e70c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p359 : run (boxS T true false) 60 9289728 1835008 147456 262144 16384 24576 0x107041e030e40c39c20c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p360 : run (boxS T true false) 60 5308416 1572864 589824 524288 24576 32768 0x320c907041e0c3b04c382e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
