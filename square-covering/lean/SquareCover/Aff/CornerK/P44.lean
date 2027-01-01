import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p125 : run (boxS T true false) 60 2654208 524288 294912 524288 24576 32768 0x320c90701e0c3830e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p126 : run (boxS T true false) 60 3244032 524288 294912 524288 24576 32768 0x1070e041c390209c0827808270421e70c3830e43204c9e030e4c3830e0c3930e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p127 : run (boxS T true false) 60 3833856 262144 294912 262144 24576 32768 0xc139300c9304e4e0c380039e4c20930e082409c393930c0393830380e4e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
