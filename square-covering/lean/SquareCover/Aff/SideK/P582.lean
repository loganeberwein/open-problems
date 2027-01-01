import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1679 : run (boxS T true true) 60 7888896 8626176 73728 73728 16384 20480 0x41e041c2108790107810708421e7041e02409c84209082721c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1680 : run (boxS T true true) 60 7888896 8773632 73728 73728 16384 20480 0x41e01c0902790107810702421e708421c8421321e02409c82108724090272084c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1681 : run (boxS T true true) 60 7741440 8699904 73728 147456 20480 24576 0x72041c9041c8132721041c84102721c87 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
