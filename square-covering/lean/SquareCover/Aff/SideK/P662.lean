import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1906 : run (boxS T true true) 60 9068544 4866048 73728 147456 57344 61440 0x107041e041c1079082430e0c39c30e0904c13830e7810c38270430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1907 : run (boxS T true true) 60 8921088 4792320 73728 73728 61440 65536 0x107041e041c10790c138304e7041c81072413204c39e01c078301e41304e04c139c07201c3904c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1908 : run (boxS T true true) 60 8921088 4939776 73728 73728 61440 65536 0x10c3830e70c82410720c9e0421c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
