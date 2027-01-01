import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3613 : run (boxR T) 60 1114112 1966080 65536 131072 270336 278528 0x20908270c382430e09e041c2108790c3830e40e0c39c30e09041c1078301e7810c380e708430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3614 : run (boxR T) 60 1245184 1966080 65536 131072 270336 278528 0x108270840e1e01c107903824209c30e090c80e782108270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
