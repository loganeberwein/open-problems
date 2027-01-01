import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2161 : run (boxR T) 60 1441792 393216 131072 131072 90112 98304 0x830e7020c39e032430e009c39c0c3830e790804c39070324e7020c39c10c3830e780c387041e40708241e04c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2162 : run (boxR T) 60 1179648 655360 131072 131072 90112 98304 0x209087024e041c2039082790841c8107082409e708300e4e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2163 : run (boxR T) 60 1114112 917504 65536 131072 90112 98304 0x4209c390430e09c08780c90132701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
