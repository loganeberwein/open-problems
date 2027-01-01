import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1790 : run (boxS T true true) 60 8110080 9142272 147456 294912 16384 24576 0x200902790802409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1791 : run (boxS T true true) 60 8847360 7667712 589824 589824 16384 24576 0xc3907030e41e041c107b030e41c0c390278107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1792 : run (boxS T true true) 60 8847360 8847360 589824 589824 16384 24576 0x107041e0404c139c101304e7b0241c0c902781081304e7024204c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1793 : run (boxS T true true) 60 5308416 5898240 589824 1179648 24576 32768 0x30e01c07b0c380701ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
