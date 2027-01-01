import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p907 : run (boxS T true true) 60 3981312 8552448 147456 294912 32768 40960 0x107020908278041e4041e01079e041c041e0824209c107902409c1078209082704e79020c90827804c81324209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p908 : run (boxS T true true) 60 3686400 9142272 147456 294912 32768 40960 0x10720c904c832720c90c84321c8327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p909 : run (boxS T true true) 60 3981312 8994816 147456 147456 32768 40960 0x10702090827808421e40824209e01079e041c041e0107901078027041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
