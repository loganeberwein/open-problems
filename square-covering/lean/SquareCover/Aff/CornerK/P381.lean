import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1044 : run (boxS T true false) 60 8699904 4063232 147456 131072 8192 16384 0xc3830e7030e0c39e01304e04c139c04c1381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1045 : run (boxS T true false) 60 8994816 3276800 147456 131072 8192 16384 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1046 : run (boxS T true false) 60 8994816 3538944 147456 131072 8192 16384 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
