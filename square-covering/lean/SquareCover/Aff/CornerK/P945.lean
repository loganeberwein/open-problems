import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2531 : run (boxR T) 60 2031616 1900544 65536 65536 126976 131072 0x10270409e024c09390c30e138270409c102780930241e430e130c384e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2532 : run (boxR T) 60 2031616 2031616 65536 65536 122880 126976 0x30e01c1079040c9c10278130841e7041c09027810701e41030e70240c39e0841c2139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2533 : run (boxR T) 60 2031616 2031616 65536 65536 126976 131072 0x90c380701e70383041e430e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
