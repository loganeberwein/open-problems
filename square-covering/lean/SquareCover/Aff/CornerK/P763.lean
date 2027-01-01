import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2039 : run (boxR T) 60 589824 1507328 65536 65536 73728 81920 0x10700078784010278402409e0210879e1e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2040 : run (boxR T) 60 720896 1441792 65536 131072 73728 81920 0x107041e041c10790430e0c079c10c380701e78107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2041 : run (boxR T) 60 851968 1179648 65536 131072 73728 81920 0x107041e04c138024c907241c1304e09027904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2042 : run (boxR T) 60 983040 1114112 65536 65536 73728 81920 0x20907024e01c20900e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
