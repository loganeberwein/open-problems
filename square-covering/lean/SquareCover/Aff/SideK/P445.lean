import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1286 : run (boxS T true true) 60 5603328 294912 294912 294912 24576 32768 0x1304e04c139030e0c39c0c3830e780c3830e7030e0c39e704c1381304e40c3830e7030e0c39e030e0c39c0c38301e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1287 : run (boxS T true true) 60 5603328 884736 294912 294912 24576 32768 0x10c3870430e1e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1288 : run (boxS T true true) 60 5308416 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
