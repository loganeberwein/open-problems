import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4770 : run (boxR T) 60 1376256 1376256 65536 65536 360448 368640 0x30e0c390209c07813041e70c380701e4107040e09e041c1079e0c07830e43041e01c39c0701e0c1390c13830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4771 : run (boxR T) 60 1376256 1507328 65536 65536 360448 368640 0x2039080e70c138130e430e0c39e0c3832430e0c39c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
