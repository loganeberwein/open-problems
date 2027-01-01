import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1151 : run (boxS T true true) 60 2949120 589824 589824 589824 16384 24576 0x107041e0c3830e40e0c39c30e10c3830e7b041c107830e10c3830e70c38430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1152 : run (boxS T true true) 60 2949120 1769472 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1153 : run (boxS T true true) 60 4128768 589824 589824 589824 16384 24576 0x107041e0c3830e430e01c079c30e0c390c38107041e7b041c107830e0c390130e70c3830e40c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
