import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p638 : run (boxS T true false) 60 8552448 3932160 294912 262144 24576 32768 0xc39c030e780c381304e7030e04c0939e70030e701e030e04c39c0279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p639 : run (boxS T true false) 60 9142272 3407872 294912 262144 24576 32768 0x107041e041c1079041c1078107041e7041c10781070241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p640 : run (boxS T true false) 60 9142272 3932160 294912 262144 24576 32768 0xc39c030e780c3830e7030e0c39e70030e700c39e030e0c39c0c38304e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
