import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2094 : run (boxR T) 60 1769472 131072 65536 131072 81920 90112 0x1084c209381304e704209303824e0824c20939e041304e04c139c104c213813041e7904c10781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2095 : run (boxR T) 60 1638400 393216 65536 131072 81920 90112 0xc3830e7030e0c39e0321c0790c0e0c3907830e0c3930c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2096 : run (boxR T) 60 1769472 393216 65536 131072 81920 90112 0xc3830e7030e0c39e030e0c39c0c3832790c380c3830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
