import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p77 : run (boxS T true false) 60 3686400 917504 147456 131072 40960 49152 0xc39c20902780c380e70824209e70c3830e4320c9e00380e70824209e021c2090879c30e0c390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p78 : run (boxS T true false) 60 3981312 786432 147456 262144 40960 49152 0xc3870e0c39030e0c3930c0393830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p79 : run (boxS T true false) 60 4423680 524288 294912 524288 40960 49152 0xc387030e1e0c39030e0c3930c3830e4e7030e1c0c387830e40c3830e4c30e0c3939e3 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
