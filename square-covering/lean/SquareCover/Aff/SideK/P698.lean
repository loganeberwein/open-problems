import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2013 : run (boxR T) 60 884736 1277952 32768 32768 69632 73728 0x108720c2107908409c810702409e720078240421e09c10272041c901087279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2014 : run (boxR T) 60 983040 1179648 65536 131072 65536 73728 0x903827021007878430107801e420139e1e0421c090279024c04e0390827830e108270c38241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
