import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3000 : run (boxR T) 60 1835008 262144 262144 262144 196608 204800 0x1304e0c908704c13824209e082421c2090c827b04c13830e4209c130e09087821082704209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3001 : run (boxR T) 60 1835008 786432 262144 262144 196608 204800 0x30e0830e4070e041c1079c0c390c38107041e7b041c078090c3810701e7024201c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
