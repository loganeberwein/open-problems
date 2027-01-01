import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1599 : run (boxS T true true) 60 9142272 4423680 294912 294912 24576 32768 0x10c3830e704070e0c39e030e1c0c879041c1078107041e70430e0c39c10c3830e78087021e4107041e0241c0c39079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1600 : run (boxS T true true) 60 5308416 589824 589824 589824 32768 40960 0x10c830e70420c39e02430e0c39c10c3830e7b0409c1078090c3830e7030e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1601 : run (boxS T true true) 60 5308416 1769472 589824 589824 32768 40960 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
