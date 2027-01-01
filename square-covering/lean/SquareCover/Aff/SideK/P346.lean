import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p995 : run (boxS T true true) 60 8552448 2949120 294912 589824 16384 24576 0x41c10790107041e7010724041c9e0107041e4041c1079c041c9010727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p996 : run (boxS T true true) 60 9142272 2949120 294912 589824 16384 24576 0x3900e70107041e404c1079e02409c0c10790304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p997 : run (boxS T true true) 60 8552448 3833856 294912 294912 16384 24576 0xc390703830e41e04c1381304e41c1304e04c1390790c38107041e7041c8132041c90724041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p998 : run (boxS T true true) 60 8331264 4276224 73728 147456 16384 20480 0x41c907 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
