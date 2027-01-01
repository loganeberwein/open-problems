import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2610 : run (boxR T) 60 524288 524288 524288 524288 303104 311296 0x30e0b010827830824ee0c3830ec320c3bb0824209c80ec20c3b80e0cb0c82ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2611 : run (boxR T) 60 1572864 524288 524288 524288 303104 311296 0x3041e0c13b041c107821070421ee0c3813041ec3041e01c1087bb04c3830ec20b8130e0c3b080eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
