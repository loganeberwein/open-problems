import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p339 : run (boxS T true false) 60 6193152 524288 294912 524288 49152 57344 0x30e130c384e00c39c030e7930c384c30e138030e700c39e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p340 : run (boxS T true false) 60 6782976 524288 294912 524288 49152 57344 0x30e00e1c0c87930824c384e01c38070e40c39c030e7930c384c30e138030e700c39e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
