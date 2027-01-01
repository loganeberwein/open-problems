import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2049 : run (boxR T) 60 983040 1507328 65536 65536 73728 81920 0x878708240e09c09078070824209e420901c8041e72084209c07203904c83279e00421e10209007827801e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2050 : run (boxR T) 60 655360 1835008 131072 262144 73728 81920 0x209027041e08240701e01c079c0e09041c107807041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2051 : run (boxR T) 60 851968 1638400 65536 65536 73728 81920 0x82409c9009072701e0421c093807084209e420908272041c2090279c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
