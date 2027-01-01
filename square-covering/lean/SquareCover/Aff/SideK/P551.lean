import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1593 : run (boxS T true true) 60 8626176 5087232 73728 73728 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1594 : run (boxS T true true) 60 8626176 5087232 73728 73728 18432 20480 0xc3901c078107041e7030e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1595 : run (boxS T true true) 60 8626176 5234688 73728 73728 16384 20480 0x107041e0430e01c079c10c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1596 : run (boxS T true true) 60 8773632 5087232 73728 73728 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
