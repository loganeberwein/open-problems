import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2140 : run (boxR T) 60 1703936 655360 131072 131072 81920 90112 0x304e04c0939080e7024c2039380e0c3930c38304e41e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2141 : run (boxR T) 60 1638400 851968 65536 65536 81920 86016 0x301e0c39084c210781070409e701c07830e421070c38242039e040e09c10c38279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2142 : run (boxR T) 60 1605632 851968 32768 65536 86016 90112 0x10c3830e70840701e0c39e0421c10879024c0e0c39380e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
