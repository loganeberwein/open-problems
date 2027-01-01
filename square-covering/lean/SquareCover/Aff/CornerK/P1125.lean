import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3013 : run (boxR T) 60 917504 1310720 131072 262144 196608 204800 0x3201c90c20938093082409e70382420908270209e04209c079e03830e40701e01c9c203903830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3014 : run (boxR T) 60 786432 1835008 262144 262144 196608 204800 0x30409e01c209080e7b080e40e039c30e0c10790383041e780e0c90c80e70383041e430e0c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
