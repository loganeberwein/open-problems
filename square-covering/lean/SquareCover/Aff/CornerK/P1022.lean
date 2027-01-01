import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2732 : run (boxR T) 60 1507328 1376256 65536 65536 147456 155648 0x2090c3830e7080e4301e01c03830e79e03810724301e009c0383279c2100e0c39c0c878087279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2733 : run (boxR T) 60 1507328 1507328 65536 65536 147456 155648 0x209080701e7083041e4201c1079e0c3810704e40e041c39c30e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2734 : run (boxR T) 60 1179648 1835008 131072 262144 147456 155648 0x30e0c90c8327084209e0830e430e01c079c2090c380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
