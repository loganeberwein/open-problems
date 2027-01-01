import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2101 : run (boxR T) 60 1638400 917504 65536 131072 81920 90112 0x701e0c39021c08780701e40e0c0939c087021e0c390c380930c3824e7830e104c1380701e70413041e021c0879e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2102 : run (boxR T) 60 1769472 917504 65536 131072 81920 90112 0x701e0c390c380701e41c0701e01c079027830e0c90138130e70c3841304e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2103 : run (boxR T) 60 1966080 655360 131072 131072 81920 90112 0x90703830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
