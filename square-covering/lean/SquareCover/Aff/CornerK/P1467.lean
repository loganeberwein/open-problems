import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3906 : run (boxR T) 60 196608 1638400 65536 65536 294912 303104 0x30e0c390c3830e70c3830e43009e0c08279e0c3830e430e0c39c30e0c390c10827830824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3907 : run (boxR T) 60 196608 1769472 65536 65536 294912 303104 0x30e04c390c3830e70c3830e430e0c39e04c38130e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
