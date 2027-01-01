import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3234 : run (boxR T) 60 1835008 786432 262144 262144 237568 245760 0x210827084209e082430e09c2090c3827b084209c21082782090c38270824209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3235 : run (boxR T) 60 65536 1179648 65536 131072 237568 245760 0x30e041c3904c108278090704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3236 : run (boxR T) 60 196608 1179648 65536 131072 237568 245760 0x20908327041e0c381070e4070e024209c079c20c90832790824209c209082783204c390c3807270c830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
