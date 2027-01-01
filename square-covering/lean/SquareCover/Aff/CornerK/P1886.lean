import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4983 : run (boxR T) 60 851968 851968 65536 65536 385024 393216 0xe0c07907041c07830e404e0c9e0c82421c3210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4984 : run (boxR T) 60 851968 983040 65536 65536 385024 393216 0x2039038301e70380e4320c39e0c38304e430e0c9c30e041c10790c8304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4985 : run (boxR T) 60 983040 917504 65536 131072 385024 393216 0x1070241e024039c0e0c903830e79041c0907810702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
