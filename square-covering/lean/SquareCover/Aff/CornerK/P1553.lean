import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4124 : run (boxR T) 60 1310720 786432 262144 262144 311296 319488 0x320c3908327082421e0832420c9c210380e7b040e1c041e0390c3830e7830e0390c3830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4125 : run (boxR T) 60 1638400 131072 65536 131072 311296 319488 0x2090827041e08324320c39c09082790c832410701e041c079c20901c827830e0c390209c0781083270e70824320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
