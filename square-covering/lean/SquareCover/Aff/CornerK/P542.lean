import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1443 : run (boxS T true true) 60 8626176 3391488 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1444 : run (boxS T true true) 60 8773632 3391488 73728 147456 0 4096 0x107041e4041c1079c041c10790107041e790041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1445 : run (boxS T true true) 60 8699904 3391488 147456 147456 4096 8192 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
