import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p118 : run (boxS T true false) 60 3244032 524288 294912 524288 16384 24576 0x107041e0409c107901c1078108270421e701c07810704e41321e0c8241c3820930e4c30e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p119 : run (boxS T true false) 60 3686400 262144 147456 262144 16384 24576 0x30e70c38240c9e0c832430e0c39c2090c832793 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
