import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p848 : run (boxS T true false) 60 8552448 2621440 294912 524288 57344 65536 0x30e0c390c3830e7041e0c3830e430e0c39c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p849 : run (boxS T true false) 60 9142272 2621440 294912 524288 57344 65536 0x30e0c390c3830e7041c10783041e4304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p850 : run (boxS T true false) 60 4866048 3276800 147456 131072 0 8192 0x10704e0324209c2139070e0c3830e4c8130e032409c093930e41c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p851 : run (boxS T true false) 60 4792320 3473408 73728 65536 0 4096 0x30e0c393204c80c9324c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
