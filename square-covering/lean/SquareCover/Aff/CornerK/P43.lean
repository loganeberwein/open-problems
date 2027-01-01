import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p122 : run (boxS T true false) 60 4423680 524288 294912 524288 16384 24576 0x701e040c39c1030e780c3830e7030e0c39e4c1030e7040c39e030e0c39c0c3830e793b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p123 : run (boxS T true false) 60 589824 524288 589824 524288 24576 32768 0x701e0c3830e4c30e0c393b0430e039c10c07830e78304e0c39304c03938130380e4e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p124 : run (boxS T true false) 60 1769472 524288 589824 524288 24576 32768 0x701e0c3830e4c30e0c393b01c07830e0c3930c3830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
