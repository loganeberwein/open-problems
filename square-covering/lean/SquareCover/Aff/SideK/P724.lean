import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2092 : run (boxR T) 60 589824 1376256 65536 65536 73728 81920 0x10c3830e700720390409c380e7800784041e1e408704c810704e420c9e0c0409e01079038082409e79e041c10087879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2093 : run (boxR T) 60 589824 1507328 65536 65536 73728 81920 0x1070087840842039e1e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2094 : run (boxR T) 60 720896 1441792 65536 131072 73728 81920 0x107041e041c10790430e0c39c10c3830e78107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
