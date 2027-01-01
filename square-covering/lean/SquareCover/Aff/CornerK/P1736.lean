import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4595 : run (boxR T) 60 1638400 1900544 65536 65536 344064 352256 0x30e041c13903813270c82421e041c380e430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4596 : run (boxR T) 60 1638400 2031616 65536 65536 344064 352256 0x3009e0c390c09027807041e7041c138070e41320c39e082430e09c0e090c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
