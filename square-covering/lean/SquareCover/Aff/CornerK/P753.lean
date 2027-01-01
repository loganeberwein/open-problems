import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2008 : run (boxR T) 60 1769472 655360 65536 131072 73728 81920 0x13004e4e04c13830e4c1304e01c0793903830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2009 : run (boxR T) 60 1703936 917504 131072 131072 73728 81920 0x30e01c07900701e0c39c01c07830e780c3870e701c0780701e401c07830e700701e0c39e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2010 : run (boxR T) 60 1966080 655360 131072 131072 73728 81920 0x30e04c013939070c13804c13930138130e4e409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
