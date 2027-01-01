import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p546 : run (boxS T true false) 60 4939776 3735552 73728 65536 20480 22528 0x107041e041c10790c107813041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p547 : run (boxS T true false) 60 4939776 3735552 73728 65536 22528 24576 0x13041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p548 : run (boxS T true false) 60 4939776 3866624 73728 65536 20480 24576 0x701e01c079c01c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p549 : run (boxS T true false) 60 4866048 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
