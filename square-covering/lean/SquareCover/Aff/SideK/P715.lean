import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2065 : run (boxR T) 60 1507328 589824 65536 65536 73728 81920 0x304e04c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2066 : run (boxR T) 60 1507328 720896 65536 65536 73728 77824 0x1038270430e09e01c0790c381304e70430e09c10c382780701e41304e00e4c0e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2067 : run (boxR T) 60 1507328 720896 65536 65536 77824 81920 0x20c3930c3830e41e0841c2102790830e70c3830e41c304e01c079080e7830e090830e70c382430e0c39e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
