import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2327 : run (boxR T) 60 786432 262144 262144 262144 114688 122880 0x20930380e4e030e0c39c07b0c3832430e0c39c3210c3830e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2328 : run (boxR T) 60 786432 786432 262144 262144 114688 122880 0x701e010790c381304e7013240c39e08241c3b0430e0c39c2090c38301e783080e4209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2329 : run (boxR T) 60 1310720 262144 262144 262144 114688 122880 0x3024e0209c03830e7b024c209380c3830e7030e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
