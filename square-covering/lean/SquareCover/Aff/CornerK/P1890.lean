import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4995 : run (boxR T) 60 1638400 393216 65536 131072 385024 393216 0x4e04c139082704c07810701e40e0c39e04c10781301e42039c07201c90c38304e7904c10781300e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4996 : run (boxR T) 60 1769472 393216 65536 131072 385024 393216 0x2090708241e08241c0e013902790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4997 : run (boxR T) 60 1966080 262144 131072 262144 385024 393216 0x30e0c39082704c107813041e430e0c39e0824209c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
