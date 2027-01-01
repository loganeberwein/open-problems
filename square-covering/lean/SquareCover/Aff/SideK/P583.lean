import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1682 : run (boxS T true true) 60 7888896 8699904 73728 147456 20480 24576 0x242039e009c041e041c901078107279020107908041e7809027010781072407041e02409c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1683 : run (boxS T true true) 60 8110080 8552448 147456 294912 16384 24576 0x107041e02409c0010790380409e7900107802409e4041e0090279e7904c138090700107802409e420139e4009079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1684 : run (boxS T true true) 60 7741440 8994816 73728 147456 16384 20480 0x1c0790107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
