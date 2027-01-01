import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p113 : run (boxS T true false) 60 4276224 2883584 147456 262144 57344 65536 0x30e0c9070841e0c8241c107904c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p114 : run (boxS T true false) 60 4571136 2883584 147456 262144 57344 65536 0xc82701e030e41c0907904c38130e701c381304e4320c9e0c83241c138210704e430e0c9c130e0c3908790841c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p115 : run (boxS T true false) 60 294912 3407872 294912 262144 16384 24576 0x1304e041c1390c83270c8324e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
