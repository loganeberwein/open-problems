import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2618 : run (boxR T) 60 524288 524288 524288 524288 319488 327680 0x320b0078130824209ee0c38304ec320c3bb0824209c2093830ec20b820c07b0c07832ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2619 : run (boxR T) 60 1572864 524288 524288 524288 319488 327680 0x209087082409e0841c13b041c3830ee01c078304ec30e084209c0827bb0832c20b82021cb0c382ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
