import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4747 : run (boxR T) 60 983040 1376256 65536 65536 360448 368640 0x320c390c3830e70c3830e430e0c39e041c0781304e430e0c9c30e04c390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4748 : run (boxR T) 60 983040 1507328 65536 65536 360448 368640 0x20c390c3830e70832430e0c39e04c381070e430e041c079c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4749 : run (boxR T) 60 655360 1703936 131072 131072 360448 368640 0x10701e041c1079041c107810270409e701c078107041e4107041e0409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
