import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4908 : run (boxR T) 60 1638400 917504 65536 131072 376832 385024 0x130e041c390c38270c3830e4209e04c13830e43209c30e0c9087904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4909 : run (boxR T) 60 1769472 917504 65536 131072 376832 385024 0x301e0c390841c13830e7041c1078070241e4130e0c39e0840e1c0e090c382790c83241c2107820908708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
