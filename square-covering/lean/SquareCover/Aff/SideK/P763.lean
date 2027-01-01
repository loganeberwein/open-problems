import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2206 : run (boxR T) 60 1900544 917504 65536 131072 90112 98304 0x30e090c3830e701c07830e4130384e04c1079e04301e0c39c2101c07830e7904c203938203930c38304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2207 : run (boxR T) 60 2031616 917504 65536 131072 90112 98304 0x30e0c390270c38240e0c39e08430e0c39c10c3830e790c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
