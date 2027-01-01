import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5221 : run (boxR T) 60 1769472 393216 65536 131072 409600 417792 0x2090c3830e7082430e0c39e0c3830e430e0c39c30e0c390c3830e790c3830e430e09c30e0c390c382782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5222 : run (boxR T) 60 1966080 131072 131072 131072 409600 417792 0x1304e0c390c382704c13830e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
