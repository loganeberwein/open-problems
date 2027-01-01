import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3617 : run (boxR T) 60 1966080 1179648 131072 131072 270336 278528 0x10870421e01c079082430e09c2090c3827810870421e7041c10780701e42090827084209e0421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3618 : run (boxR T) 60 1966080 1441792 131072 131072 270336 278528 0x30e0c9041c07830e70c382430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3619 : run (boxR T) 60 1835008 1835008 262144 262144 270336 278528 0x2108270824209e0c3832430e0c9c32090c827b0382421c30e0c39078108270421ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
