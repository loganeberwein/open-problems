import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p335 : run (boxS T true false) 60 7962624 524288 294912 524288 40960 49152 0xe101304e70c380e404c39e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p336 : run (boxS T true false) 60 8847360 524288 589824 524288 40960 49152 0x30e101304e70c38404c139e30c82404c39c21030e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p337 : run (boxS T true false) 60 5013504 524288 294912 524288 49152 57344 0x30e130c384e00c39c030e7930c384c30e138030e700c39e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p338 : run (boxS T true false) 60 5603328 524288 294912 524288 49152 57344 0x30e130c384e00c39c030e7930c384c30e138030e700c39e4e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
