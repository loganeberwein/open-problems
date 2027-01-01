import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p255 : run (boxS T true false) 60 5160960 393216 147456 131072 20480 24576 0x701e1030e0c3930c3830e4e701c07840c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p256 : run (boxS T true false) 60 5013504 786432 294912 262144 16384 24576 0xc3870430e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p257 : run (boxS T true false) 60 5455872 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p258 : run (boxS T true false) 60 5455872 393216 147456 131072 16384 20480 0x10c384c30e1380c380701e7030e01c079e70430e130c384e030e01c079c0c380701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p259 : run (boxS T true false) 60 5455872 393216 147456 131072 20480 24576 0x701e1030e0c3930c3830e4e701c07840c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p260 : run (boxS T true false) 60 5750784 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
