import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1685 : run (boxS T true true) 60 7888896 8921088 73728 73728 16384 20480 0xe0102790107802409e7041c8410721e041c82108724107208421c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1686 : run (boxS T true true) 60 7888896 9068544 73728 73728 16384 20480 0x20107908041e7041c8410721e041c2138108724107208421c9c079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
