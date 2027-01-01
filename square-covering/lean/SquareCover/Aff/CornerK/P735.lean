import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1961 : run (boxR T) 60 1835008 1572864 262144 524288 65536 73728 0xb0380ee01c0782104c1380701e70841304e01c079ec0701e0841304e01c079c2104c1380701e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1962 : run (boxR T) 60 131072 262144 131072 262144 73728 81920 0x20c139070c2090780930380e4209e430e0c139e01c0780701e40e04c139c0720c390c381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
