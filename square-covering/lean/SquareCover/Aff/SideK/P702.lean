import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2024 : run (boxR T) 60 917504 1966080 131072 131072 65536 73728 0x2090107827021082780724007824041e0079e041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2025 : run (boxR T) 60 1179648 1310720 131072 262144 65536 73728 0x1070c078041e43041e01079e041304e01c079c10c3870421e01079041c10780870c38409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2026 : run (boxR T) 60 1441792 1310720 131072 262144 65536 73728 0xe0430e01c079c10c1380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2027 : run (boxR T) 60 1310720 1835008 262144 262144 65536 73728 0x20b041c32010790c8041e781070c8041e43201079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
