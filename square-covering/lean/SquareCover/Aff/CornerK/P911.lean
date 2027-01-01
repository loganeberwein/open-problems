import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2440 : run (boxR T) 60 1769472 1966080 65536 131072 114688 122880 0x30e0c3824c30e09390870c3830e0930c3824e421e009c0278242024c0939c027009e090809300e4e7904c381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2441 : run (boxR T) 60 1900544 1703936 65536 131072 114688 122880 0x1070e041c390841c10781070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
