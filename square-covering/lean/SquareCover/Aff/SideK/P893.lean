import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2599 : run (boxR T) 60 1572864 524288 524288 524288 278528 286720 0x23082e0301ec20bb0c3830ec3041e0c107b830e0c3b0c10783041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2600 : run (boxR T) 60 524288 1572864 524288 524288 278528 286720 0x20cb02e0c832c01e0c07bb0380701ec30e041c1087b81070824209e04209c2093b0824c3807041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2601 : run (boxR T) 60 1572864 1572864 524288 524288 278528 286720 0x308e032c0bb082c30e0c13b820b0c10783041eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
