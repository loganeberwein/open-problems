import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4903 : run (boxR T) 60 1638400 393216 65536 131072 376832 385024 0x10701e01c90c3830e70430e04c39e01c8430e0c39c10c8327904c0e0c39078039070c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4904 : run (boxR T) 60 1769472 393216 65536 131072 376832 385024 0x20390704c1381304e4209e0138304e409c13041e04c0790380e7904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
