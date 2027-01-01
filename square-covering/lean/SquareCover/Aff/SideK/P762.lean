import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2203 : run (boxR T) 60 1736704 983040 32768 65536 94208 98304 0x7021e0c390c0780e42039c0701e0c390c38304e7810c3830e708430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2204 : run (boxR T) 60 1802240 983040 32768 65536 94208 98304 0x701e0c390c38241c30e09078102704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2205 : run (boxR T) 60 1966080 655360 131072 131072 90112 98304 0x209030e0c39c0c387807270c3830e40721e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
