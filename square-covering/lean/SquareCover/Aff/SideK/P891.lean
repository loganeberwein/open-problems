import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2594 : run (boxR T) 60 524288 524288 524288 524288 270336 278528 0x1070e041c3b0c2093832e041c381070ec20cbb084c107830ec1304e0b82308ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2595 : run (boxR T) 60 1572864 524288 524288 524288 270336 278528 0x30e30c38e0301ec0bb04c1382c130e0c3b820b0c3830eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
