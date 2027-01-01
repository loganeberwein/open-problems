import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2076 : run (boxR T) 60 1966080 655360 131072 131072 73728 81920 0x30e04c039390704c1380c39303830e4e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2077 : run (boxR T) 60 1966080 917504 131072 131072 73728 81920 0x30e0c390c840c39c10c3830e780c3830e7030e1e70c3830e410c3830e70430e09e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2078 : run (boxR T) 60 131072 1310720 131072 262144 73728 81920 0x107041e0c381304e430e0c39c30e04c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
