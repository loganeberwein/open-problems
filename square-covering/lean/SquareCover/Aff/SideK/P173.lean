import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p508 : run (boxS T true false) 60 8847360 2621440 589824 524288 57344 65536 0xe03908270c3830e430e0c39e041c0e0390827b0832409c090780907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p509 : run (boxS T true false) 60 4792320 3276800 73728 131072 16384 20480 0x304e041c1390870841e041c138130e41c107904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p510 : run (boxS T true false) 60 4939776 3211264 73728 65536 16384 20480 0x30e0c390c82708241e0c38304e41c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
