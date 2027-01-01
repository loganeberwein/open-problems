import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p433 : run (boxS T true false) 60 7372800 786432 294912 262144 24576 32768 0x30e0c390087030e09e0c079c0e0390c832780c0780e70824321e7021c0c87802704e4320c90701e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p434 : run (boxS T true false) 60 7962624 524288 294912 524288 24576 32768 0x320c90c3830e70830e4301e01c079e04c0938130824e4c03930300e4e4e0384c3084e00c39c03279393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
