import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4010 : run (boxR T) 60 1998848 196608 32768 65536 303104 307200 0x701e01c390c3830e40e039c3210c3830e7830e0c90c3830e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4011 : run (boxR T) 60 2064384 196608 32768 65536 303104 307200 0x3210c3830e70430e0c9e0430e0c39c10c879041c30e0c390780e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4012 : run (boxR T) 60 1998848 196608 32768 65536 307200 311296 0x10c3832701e04321c07903830e41c30e0c3900e7830e0c39070c3832430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
