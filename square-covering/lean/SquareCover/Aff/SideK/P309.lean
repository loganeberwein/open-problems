import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p887 : run (boxS T true true) 60 3981312 8699904 147456 147456 24576 28672 0x10790041e7900078041e404e0139e70824209c820908272420908272082421c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p888 : run (boxS T true true) 60 3981312 8699904 147456 147456 28672 32768 0x1030e70824209c8209082724209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p889 : run (boxS T true true) 60 3686400 9142272 147456 294912 24576 32768 0x90279002409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
