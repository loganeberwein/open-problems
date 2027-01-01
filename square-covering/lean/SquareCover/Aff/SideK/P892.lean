import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2596 : run (boxR T) 60 524288 1572864 524288 524288 270336 278528 0x1070e041c3b02e041c381070ec301e0c0827bb00ec3041e0409c13b8100e708240e039e0824209c2093b0824c3813041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2597 : run (boxR T) 60 1572864 1572864 524288 524288 270336 278528 0x308e02c0bb0c0e03b80b0380eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2598 : run (boxR T) 60 524288 524288 524288 524288 278528 286720 0x320cb0c210780ee0c3832c0e0cbb0824c80ec0720cb82308ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
