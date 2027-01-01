import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3246 : run (boxR T) 60 327680 1376256 65536 65536 241664 245760 0x107041e0c107904209c090781308421e704c38107041e41070e02409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3247 : run (boxR T) 60 327680 1507328 65536 65536 237568 245760 0x30e0c390c3830e70c380e410704e041c1079e03824320c9c0e090c10780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
