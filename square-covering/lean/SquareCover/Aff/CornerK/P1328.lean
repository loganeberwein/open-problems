import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3559 : run (boxR T) 60 65536 1179648 65536 131072 270336 278528 0x209038270c380e430e0c39e0824209c209082790c3830e430e0c39c30e0c90c38327820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3560 : run (boxR T) 60 196608 1179648 65536 131072 270336 278528 0x107024209e041c108790824209c0e090c380e78108708240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3561 : run (boxR T) 60 65536 1441792 65536 131072 270336 278528 0x20907041e0841c107904209c1087810701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
