import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2058 : run (boxR T) 60 1343488 753664 32768 32768 73728 77824 0x2101c07830e7010784070c84102721e0c079e0421c10c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2059 : run (boxR T) 60 1409024 720896 32768 65536 73728 77824 0x10c07830e70840701e0c39e021c10879080e4c30e0c1393830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2060 : run (boxR T) 60 1343488 688128 32768 32768 77824 81920 0xc90720093830e4c041c3903279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
