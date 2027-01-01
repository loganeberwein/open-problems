import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p443 : run (boxS T true false) 60 8847360 524288 589824 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e30c383041e430e0c1079c30e0c390c3830e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p444 : run (boxS T true false) 60 5308416 524288 589824 524288 40960 49152 0x701e1030e130c384e701c07840c384c30e139e301c07840c384c30e139c0701e1030e130c384e78e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
