import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p115 : run (boxS T true false) 60 589824 524288 589824 524288 16384 24576 0x107041e0c3830e4c30e0c393b040e09c10c3830e78301e0c07930409c1030e78070430e0c39e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p116 : run (boxS T true false) 60 1769472 524288 589824 524288 16384 24576 0x107041e0c3830e4c30e0c393b041c107830e0c3930c3830e4ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p117 : run (boxS T true false) 60 2654208 524288 294912 524288 16384 24576 0x107041e0c3830e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
