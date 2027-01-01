import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1050 : run (boxS T true false) 60 8994816 4063232 147456 131072 8192 16384 0xc3830e7030e0c39e01304e04c139c04c1381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1051 : run (boxS T true false) 60 9289728 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e01304e04c139c04c1381304e79030e40c39c0c39030e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
