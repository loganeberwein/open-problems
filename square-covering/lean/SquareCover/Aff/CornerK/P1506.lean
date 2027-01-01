import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4006 : run (boxR T) 60 1900544 65536 65536 65536 307200 311296 0x107080e41e00e41c30e0c390790c38304e70c3830e409c320c9080e7830e0c39080e70430e0c39e41304e04c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4007 : run (boxR T) 60 1900544 196608 65536 65536 303104 307200 0x30e0c390430e0c9c07810c8701e70c824070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
