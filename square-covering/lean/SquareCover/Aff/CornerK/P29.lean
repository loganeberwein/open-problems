import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p82 : run (boxS T true false) 60 3096576 262144 147456 262144 0 8192 0x701e041c10790430e0c39c10c3830e7830e0c3901c078030e700c39e70c3830e40701e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p83 : run (boxS T true false) 60 3391488 262144 147456 262144 0 8192 0x701e041c10790430e0c39c10c3830e7830e0c3901c078030e700c39e70c3830e40701e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
