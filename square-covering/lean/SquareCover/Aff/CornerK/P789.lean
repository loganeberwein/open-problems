import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2104 : run (boxR T) 60 1900544 917504 65536 131072 81920 90112 0xc38327030e1e0c3904c138130e4c130e0c0790780701e0c390701c3830e404c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2105 : run (boxR T) 60 2031616 917504 65536 131072 81920 90112 0x21c07830e70070e0c39e09004e4c04c139381304e01c07930c0780701e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
