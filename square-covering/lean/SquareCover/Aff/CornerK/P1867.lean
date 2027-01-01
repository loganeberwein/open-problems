import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4931 : run (boxR T) 60 983040 1638400 65536 65536 376832 385024 0x130241e041c10790c10781070e704c3832430e0c9e041c3832430e0c9c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4932 : run (boxR T) 60 983040 1769472 65536 65536 376832 385024 0x107082409e08324209c21079041c0902782090827041e7041c3830e41070e0c39e0841c3830e41070e0c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
