import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1974 : run (boxR T) 60 1507328 720896 65536 65536 65536 73728 0x30e0904c1380701e70c07830e421070841e041c10879e040701e0c39c2101c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1975 : run (boxR T) 60 1441792 917504 131072 131072 65536 73728 0x320c3901c07830e70830e4087021e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1976 : run (boxR T) 60 1703936 262144 131072 262144 65536 73728 0x10830e4c2138107041e702421304e01c079e0c3830e41c0701e01c904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
