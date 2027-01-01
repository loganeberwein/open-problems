import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1787 : run (boxS T true true) 60 7815168 8552448 147456 294912 16384 24576 0x20107908041e7041c8410721e01c1078107241072041c9c90804e41c132108781320841c9082704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1788 : run (boxS T true true) 60 8110080 8552448 147456 294912 16384 24576 0x200902790813004e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1789 : run (boxS T true true) 60 7815168 9142272 147456 294912 16384 24576 0x9082708107240721e0107810724041e041c9c90801e4201079c10721041c878041e041c9010781072727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
