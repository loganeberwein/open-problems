import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1901 : run (boxR T) 60 1769472 131072 65536 131072 65536 73728 0xc07830e700701e01c079e030e0c39c0c07830e790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1902 : run (boxR T) 60 1638400 393216 65536 131072 65536 73728 0x30e0c390c8430e0c39c10c3830e780c3830e7030e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1903 : run (boxR T) 60 1769472 393216 65536 131072 65536 73728 0x20390c3830e40e0c39c30e10c3830e7810c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
