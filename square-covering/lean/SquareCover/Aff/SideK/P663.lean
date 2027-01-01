import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1909 : run (boxS T true true) 60 9068544 4792320 73728 73728 61440 65536 0x107041e01c079080e7041c1078107041e430e0c39e01c07830e40e0c39c0701e0c390c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1910 : run (boxS T true true) 60 9068544 4939776 73728 73728 61440 65536 0x10c38270430e0c39e0421c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1911 : run (boxS T true true) 60 8994816 5160960 147456 147456 57344 61440 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
