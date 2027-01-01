import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3184 : run (boxR T) 60 458752 1179648 65536 131072 229376 237568 0xe0390c83270c38241e0824209c209390841c210380e7810701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3185 : run (boxR T) 60 393216 1441792 131072 131072 229376 237568 0x704209e0c082790430e039c0e0390c8327810827080e4320c9e708243209c1087820908270e410703840e09e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
