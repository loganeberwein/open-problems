import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4418 : run (boxR T) 60 1900544 1966080 65536 131072 327680 335872 0x320c901c07830e7082430e09e0c381304e4209c30e04c139027904c38243209c21087810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4419 : run (boxR T) 60 2031616 1900544 65536 65536 327680 335872 0x2039080e70c38130e430e0c39e0c3832430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
