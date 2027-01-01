import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2068 : run (boxR T) 60 1376256 851968 65536 65536 73728 81920 0x30e090430e09c0e10c102782780701e701c801e40c90102727200409e1c0c90107279e0430e039c101c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2069 : run (boxR T) 60 1376256 983040 65536 65536 73728 81920 0x7024209e0c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2070 : run (boxR T) 60 1507328 917504 65536 131072 73728 81920 0x701e0c390840870421e01c079c30e090421c10382780701e7810c38270430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
