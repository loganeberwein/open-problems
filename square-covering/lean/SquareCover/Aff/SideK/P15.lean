import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p53 : run (boxS T true false) 60 4571136 393216 147456 131072 20480 24576 0x701e1030e0c3930c3830e4e701c07840c3830e4c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p54 : run (boxS T true false) 60 4423680 786432 294912 262144 16384 24576 0x10c3870430e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p55 : run (boxS T true false) 60 589824 524288 589824 524288 24576 32768 0x701e04c13830e4c1304e0c393b01c0781304e0c39304c13830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p56 : run (boxS T true false) 60 1769472 524288 589824 524288 24576 32768 0x701e04c13830e4c1304e0c393b01c0781304e0c39304c13830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
