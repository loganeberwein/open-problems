import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1439 : run (boxS T true true) 60 9068544 4644864 73728 73728 38912 40960 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1440 : run (boxS T true true) 60 9289728 4276224 147456 147456 32768 40960 0x1304e041c10790704c1078107041e41e041c1078107041e420c39c107041e041c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
