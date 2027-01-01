import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1776 : run (boxS T true true) 60 7520256 8552448 147456 294912 24576 32768 0x9082708421e080724204c9c908242039c38210c870e70430e0c39e041c107904c8210724204c9c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1777 : run (boxS T true true) 60 7225344 9142272 147456 294912 24576 32768 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1778 : run (boxS T true true) 60 7520256 8994816 147456 147456 24576 32768 0x10708421e0824209c902409c210878209082727041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
