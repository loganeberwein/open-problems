import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2263 : run (boxR T) 60 1310720 1310720 262144 262144 98304 106496 0x107024e041c13b082409c132041c9082782090827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2264 : run (boxR T) 60 1114112 1638400 65536 65536 98304 106496 0x2090270e04c2093807084209e4209c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2265 : run (boxR T) 60 1114112 1769472 65536 65536 98304 106496 0x108272041c209082790824c820907024e70841e0210827801e407082421e0210279c0932084209c90c383209027279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
