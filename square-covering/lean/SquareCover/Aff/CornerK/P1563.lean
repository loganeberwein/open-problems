import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4149 : run (boxR T) 60 1769472 851968 65536 65536 311296 319488 0x32041c390c8130e7082409e041c090783041e413041e0c1079c30e041c390c381070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4150 : run (boxR T) 60 1769472 983040 65536 65536 311296 319488 0x30e01c390c3810270e70832420c9e01c1078301e41070409e0c1079c070e041c0790c3810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
