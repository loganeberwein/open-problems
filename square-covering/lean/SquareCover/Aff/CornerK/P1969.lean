import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5200 : run (boxR T) 60 393216 917504 131072 131072 409600 417792 0x10701e041c10790c10781070241e7041c078070e410704209e04209c108279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5201 : run (boxR T) 60 655360 131072 131072 131072 409600 417792 0x701e01c1027908241c209078210708241e7041c2090781070409e4070430e0c39e0824209c20390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
