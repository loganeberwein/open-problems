import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2588 : run (boxR T) 60 1769472 1245184 65536 65536 135168 139264 0x304e04c2039027903810702409e700e409c30e0c907830e090130e708430e0c39e40902701e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2589 : run (boxR T) 60 1638400 1441792 65536 131072 131072 139264 0x32090c827041e041c390c824321c10781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
