import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2626 : run (boxR T) 60 524288 524288 524288 524288 335872 344064 0x20c3b008270824209ee01380ec209082704e03bb0824209c209087820932c20b80704e0c13b01c3821302421eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2627 : run (boxR T) 60 1572864 524288 524288 524288 335872 344064 0x3041e0c107b04c3832e04c0783024ec082720824c0907bb082c30e0b820209c087b082ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
