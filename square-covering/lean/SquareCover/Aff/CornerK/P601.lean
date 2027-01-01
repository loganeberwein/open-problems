import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1617 : run (boxS T true true) 60 8552448 4423680 294912 294912 32768 40960 0x10c3830e70430e0c39e0430e01c079c10c3807279041c1078107041e701c078070e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1618 : run (boxS T true true) 60 9142272 3833856 294912 294912 32768 40960 0x1304e04c1390827041c107813041e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1619 : run (boxS T true true) 60 8994816 4423680 147456 294912 32768 40960 0x104c13830e7041304e0c39e0430e0c39c10c38301e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
