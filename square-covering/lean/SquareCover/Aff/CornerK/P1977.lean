import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5223 : run (boxR T) 60 1900544 393216 65536 131072 409600 417792 0x2090830e708240e0c39e0c3830e430e0c39c30e0c390c3830e790c3830e430e09c30e0c390c38278210708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5224 : run (boxR T) 60 2031616 393216 65536 131072 409600 417792 0x90830e7082420c39e03830e430e0c39c30e0c390c3830e790c3830e4209c30e0c3903827821070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
