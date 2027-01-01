import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2105 : run (boxR T) 60 655360 1835008 131072 262144 73728 81920 0x204c90827041e02430e0c39c10c07830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2106 : run (boxR T) 60 851968 1638400 65536 65536 73728 81920 0x82409c900907270e041c0938308421e42108272041c2090279c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2107 : run (boxR T) 60 851968 1769472 65536 65536 73728 81920 0x107201c139024c81087272010780e40708409e01079c041c9013279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
