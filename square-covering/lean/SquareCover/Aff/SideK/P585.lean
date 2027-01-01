import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1687 : run (boxS T true true) 60 7815168 8994816 147456 147456 20480 24576 0x2409e001e0107901078304e7900902780107810724041e041c9e70107810724041e041c9c842041c9081072721e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1688 : run (boxS T true true) 60 7741440 9289728 73728 147456 16384 20480 0x1027 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1689 : run (boxS T true true) 60 7888896 9216000 73728 73728 16384 20480 0x20107908041e7041c8410721e041c1078090272410708421e02409c9c9 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
