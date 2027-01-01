import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2705 : run (boxR T) 60 917504 262144 131072 262144 417792 425984 0x7009e0c078301e404e0c1079c2090824209c0827820908270209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2706 : run (boxR T) 60 786432 786432 262144 262144 417792 425984 0xb082e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2707 : run (boxR T) 60 1572864 524288 524288 524288 417792 425984 0xe30c07804ee009c0783213084ec3204cbb081070209ec03b80824e03b0824209c0380e7830380e4eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
