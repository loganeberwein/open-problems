import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2460 : run (boxR T) 60 1376256 1179648 65536 131072 147456 155648 0x939302138130e4e024c3830e4c3213930c38324c38027021e4e0c84c0278038270e4c072100e7907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2461 : run (boxR T) 60 1507328 1114112 65536 65536 147456 155648 0x4e02409c9 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2462 : run (boxR T) 60 1507328 1245184 65536 65536 147456 155648 0x13084e41e41e000e0c3939300e4c30e13832130e4e409c024e038324c13930c84c3830e4e0c380724c213939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
