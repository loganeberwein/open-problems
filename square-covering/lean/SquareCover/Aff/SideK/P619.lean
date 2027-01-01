import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1781 : run (boxS T true true) 60 7815168 8699904 147456 147456 24576 32768 0x2409e400908279e01c07082401e09e08041e4201079c1072104c87902409c041e0c9010781072782010790383041e7279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1782 : run (boxS T true true) 60 8110080 8552448 147456 294912 24576 32768 0x72041c0790827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1783 : run (boxS T true true) 60 7815168 8994816 147456 147456 24576 32768 0x41e401079e0082420079e02409c210879020139082782090801e701c8410721e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
