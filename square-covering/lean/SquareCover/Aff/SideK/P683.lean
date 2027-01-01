import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1969 : run (boxR T) 60 1179648 917504 131072 131072 65536 73728 0x30e0c1390421c10721041c8780701e701c138213041e4107041e021c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1970 : run (boxR T) 60 1376256 589824 65536 65536 65536 73728 0x30e0c139070c1381300e4e41e024c093813041e41c0e0c3930c3830e41e0841c210279080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1971 : run (boxR T) 60 1376256 720896 65536 65536 65536 69632 0x2101c07830e708407021e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
