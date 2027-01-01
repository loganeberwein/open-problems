import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1422 : run (boxS T true true) 60 9142272 3833856 294912 294912 32768 40960 0x13041e041c107907041c1078107041e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1423 : run (boxS T true true) 60 8994816 4276224 147456 147456 32768 36864 0x107041e041c0390790c381304e7041c10780c39070c3830e41e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1424 : run (boxS T true true) 60 8994816 4276224 147456 147456 36864 40960 0x107041e041c1079030e7041c1078107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
