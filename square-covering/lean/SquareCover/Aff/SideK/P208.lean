import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p605 : run (boxS T true false) 60 9289728 3932160 147456 262144 16384 24576 0xc387030e1e40c39c030e1c0c38790c3830e7830e0c3830e4c30e0c39390c3830e70c3830e0c3930c3830e4e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p606 : run (boxS T true false) 60 4866048 3276800 147456 131072 24576 28672 0x107041e041c1079041c1078107041e708241c30e0c390780e0390270c83241e410704e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
