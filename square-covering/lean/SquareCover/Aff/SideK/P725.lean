import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2095 : run (boxR T) 60 851968 1179648 65536 131072 73728 81920 0x1304e04c138024c9072409c1304e102790830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2096 : run (boxR T) 60 983040 1114112 65536 65536 73728 81920 0x107024e01c2013908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2097 : run (boxR T) 60 983040 1245184 65536 65536 73728 77824 0x1070c107801e4039c0421c901327801c10278041e4107024e01c210879e413024e04c20c1390279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2098 : run (boxR T) 60 983040 1245184 65536 65536 77824 81920 0xe01390827020c139072404c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
