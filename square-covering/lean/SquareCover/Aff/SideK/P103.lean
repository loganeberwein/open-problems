import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p316 : run (boxS T true false) 60 8552448 524288 294912 524288 24576 32768 0x302409e041c107901c0908278107041e70c832430e0c39e030e4c0c393830e0c3930c3830e4e4c1304e04c1393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p317 : run (boxS T true false) 60 9142272 262144 294912 262144 24576 32768 0xc393030e4e0c3830e4c30e0c39393030e4c0c393830e0c3930c3830e4e4e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p318 : run (boxS T true false) 60 9142272 786432 294912 262144 24576 32768 0x30e0c107901c07830e70c38107041e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
