import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2572 : run (boxR T) 60 524288 524288 524288 524288 237568 245760 0xb007830ee009c0e101383278108270830e409ec0c870e03bb04c090783041ec130241e0cb83041321e0c107b0c3830eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2573 : run (boxR T) 60 1572864 524288 524288 524288 237568 245760 0x30e0830ec20bb0c3820b080eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
