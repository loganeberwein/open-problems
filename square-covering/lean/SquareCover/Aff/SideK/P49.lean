import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p149 : run (boxS T true false) 60 4534272 3768320 36864 32768 16384 18432 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c3041e041c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p150 : run (boxS T true false) 60 4460544 3702784 36864 32768 18432 20480 0x320c907041e0c83241c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p151 : run (boxS T true false) 60 4460544 3768320 36864 32768 18432 20480 0x3041e0c10790c3830e7041c107810704e41320c9e0c10783041e430e0c39c10704e041c1390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
