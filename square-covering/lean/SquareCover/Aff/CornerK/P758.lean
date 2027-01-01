import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2025 : run (boxR T) 60 458752 1507328 65536 65536 73728 77824 0x10107870824209e02090c82790107801e40e01079c2090278070c8072432041c9e701324e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2026 : run (boxR T) 60 458752 1507328 65536 65536 77824 81920 0x320c90c83272080e41072039c09390c832420c9c81072039041c810270e7272 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
