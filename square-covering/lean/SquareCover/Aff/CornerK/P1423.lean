import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3797 : run (boxR T) 60 229376 2031616 32768 65536 290816 294912 0x7040e1e0c1079040e039c30e0c390c830e781070380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3798 : run (boxR T) 60 327680 1638400 65536 65536 286720 290816 0x30e0c390c8327041e0c380e4320c9c320c9079041c10780907041e704c381070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3799 : run (boxR T) 60 327680 1638400 65536 65536 290816 294912 0xc907041e0c830e41c107904c13810704e7041c38130e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
