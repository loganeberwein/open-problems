import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4141 : run (boxR T) 60 2064384 196608 32768 65536 315392 319488 0x107080e41e00e41c30e0c390790c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4142 : run (boxR T) 60 1900544 393216 65536 131072 311296 319488 0x30e090c38270c3830e430e0c39e08421c20908790c380e4301e0c39c30e0c3901c3830e782090c3830e7082430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4143 : run (boxR T) 60 2031616 327680 65536 65536 311296 315392 0x30e0c390430e0c39c07810c832701e70c8324070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
