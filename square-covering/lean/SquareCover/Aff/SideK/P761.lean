import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2200 : run (boxR T) 60 1671168 983040 32768 65536 94208 98304 0x8701e01c0879010721c07830e4304e04c2139c01c900907278210c3830e7007841070240c9e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2201 : run (boxR T) 60 1769472 851968 65536 65536 90112 98304 0x30e0c39070c1381304e409e0c13813084e409c130830e4e084c21079080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2202 : run (boxR T) 60 1769472 983040 65536 65536 90112 94208 0x2101c07830e7084087021e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
