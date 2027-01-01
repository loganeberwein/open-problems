import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2097 : run (boxR T) 60 1900544 131072 65536 131072 81920 90112 0x30e0c390701c83241304e04c139e0c3830e404e039c04c1381304e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2098 : run (boxR T) 60 2031616 131072 65536 131072 81920 90112 0x30e0c3930c3830e4e0c3830e4c30e0c390790827 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
