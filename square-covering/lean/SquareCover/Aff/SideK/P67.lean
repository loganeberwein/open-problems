import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p196 : run (boxS T true false) 60 4644864 3604480 73728 65536 26624 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p197 : run (boxS T true false) 60 4497408 3473408 73728 65536 28672 32768 0x130e04c3907041e0c83241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p198 : run (boxS T true false) 60 4497408 3604480 73728 65536 28672 30720 0x1070380e421e041c0e09079041c107810704e70c3830e41c1078320c907041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
