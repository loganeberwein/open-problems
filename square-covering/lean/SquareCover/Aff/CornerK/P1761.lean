import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4660 : run (boxR T) 60 851968 1769472 65536 65536 352256 360448 0xe10c380701e70c830e4320c9e0401e00279c30e007901c3810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4661 : run (boxR T) 60 983040 1638400 65536 65536 352256 356352 0x30e0c390c0780701e70c0827830e4108270824209e0209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4662 : run (boxR T) 60 983040 1638400 65536 65536 356352 360448 0x20901c2090783009e70c0780870409e410270e082421c209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4663 : run (boxR T) 60 983040 1769472 65536 65536 352256 360448 0x1027040e1e04209c108279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
