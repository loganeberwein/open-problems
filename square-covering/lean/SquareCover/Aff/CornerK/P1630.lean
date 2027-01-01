import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4319 : run (boxR T) 60 1769472 2031616 65536 65536 319488 327680 0x701e0c390c380701e701c0278301e4304e009c321079e08240701e0c079c01e039084209c10781070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4320 : run (boxR T) 60 1900544 1703936 65536 131072 319488 327680 0x1070241e080e4209c320c3902790409c3809027041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
