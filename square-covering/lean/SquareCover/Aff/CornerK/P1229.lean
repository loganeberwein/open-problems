import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3286 : run (boxR T) 60 589824 983040 65536 65536 245760 249856 0x1e007901c138304e704c81324041e0079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3287 : run (boxR T) 60 589824 983040 65536 65536 249856 253952 0x421e01079041c20938107084e708241c082782093021e408270824209e021c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3288 : run (boxR T) 60 720896 917504 65536 131072 245760 253952 0x70421e0c10790421c041e01079041c2093810704e7810700780e40704e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
