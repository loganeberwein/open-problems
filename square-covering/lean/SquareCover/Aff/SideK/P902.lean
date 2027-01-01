import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2620 : run (boxR T) 60 524288 1572864 524288 524288 319488 327680 0x2130e0b0c07830ee0382c323b04c3832c30e0c07b8202090827b0209c209082780e0c930eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2621 : run (boxR T) 60 1572864 1572864 524288 524288 319488 327680 0x30e0c3b084c210782e0c381087041ec30e01c3bb0841c210780ec21070841e0c3b820b080eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
