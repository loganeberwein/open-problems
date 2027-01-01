import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2052 : run (boxR T) 60 851968 1769472 65536 65536 73728 81920 0x20902720421c0939024c82108272720c2108278041e4107082409e010879c02409c90093279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2053 : run (boxR T) 60 983040 1703936 65536 131072 73728 81920 0x107840421e0079e041c9007084209e010790421c209027808421e78130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
