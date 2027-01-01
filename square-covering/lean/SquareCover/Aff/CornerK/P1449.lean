import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3862 : run (boxR T) 60 917504 917504 131072 131072 294912 303104 0x1e03904c107807041e7041c20907820907082409e413041e04c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3863 : run (boxR T) 60 1179648 262144 131072 262144 294912 303104 0x30e0c390c3830e70c3830e43041e0c1079e0c3830e430e01c39c13082409e041c21082790c107830241e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3864 : run (boxR T) 60 1376256 131072 65536 131072 294912 303104 0x1070e032409c10790409c10780c908327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
