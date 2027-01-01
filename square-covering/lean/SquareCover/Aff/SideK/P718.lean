import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2073 : run (boxR T) 60 1638400 655360 65536 131072 73728 81920 0x30e04c1390704c0393813084e409e0c38301e42039c07041e01c07903830e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2074 : run (boxR T) 60 1769472 655360 65536 131072 73728 81920 0x20393038304e41e0c3830e41c30e0c3907903830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2075 : run (boxR T) 60 1703936 917504 131072 131072 73728 81920 0x30e090430e039c101c07830e780870421e70c07830e42101c07830e70840701e0c39e0421c1038279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
