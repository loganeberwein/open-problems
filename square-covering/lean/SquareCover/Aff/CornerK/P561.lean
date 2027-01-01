import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1501 : run (boxS T true true) 60 6782976 884736 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c07830e4107041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1502 : run (boxS T true true) 60 6488064 1769472 589824 589824 8192 16384 0x320c90c3830e7084209e01c3830e410701e041c39c30e0c90c3830e7b041c1078210c8270421ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1503 : run (boxS T true true) 60 5308416 2949120 589824 589824 8192 16384 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
