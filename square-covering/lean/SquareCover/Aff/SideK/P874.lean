import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2536 : run (boxR T) 60 1572864 1572864 524288 524288 188416 196608 0xb082e082c320c3bb082c3830e04c107b009c0903830e7803830e70321eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2537 : run (boxR T) 60 262144 524288 262144 524288 196608 204800 0x38324209c3830e70430e0c9e024c13b04c13830ee0c3832c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2538 : run (boxR T) 60 786432 262144 262144 262144 196608 204800 0x30e03b0c380ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
