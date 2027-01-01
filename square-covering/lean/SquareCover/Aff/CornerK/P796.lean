import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2124 : run (boxR T) 60 917504 1179648 131072 131072 81920 90112 0x130e0824209c390107270c3830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2125 : run (boxR T) 60 851968 1441792 65536 131072 81920 90112 0x1081304e704204c139e041c107904c1380e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2126 : run (boxR T) 60 983040 1376256 65536 65536 81920 90112 0x24c902704e03804e409c01c907808704c8041e4320c079e4204c03939c20c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
