import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p329 : run (boxS T true false) 60 5603328 524288 294912 524288 40960 49152 0xc387030e1e0c39030e0c3930c3830e4e7030e1c0c387830e40c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p330 : run (boxS T true false) 60 6193152 524288 294912 524288 40960 49152 0xc387030e1e0c39030e0c3930c3830e4e7030e1c0c387830e40c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
