import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p842 : run (boxS T true false) 60 5160960 2883584 147456 262144 57344 65536 0x30e039038270c3830e430e0c39e0841c30e0390380e79084209c30e0c390c87810870380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p843 : run (boxS T true false) 60 5603328 2359296 294912 262144 57344 65536 0x107041e04c10790c1078304e7041c1078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p844 : run (boxS T true false) 60 5603328 2883584 294912 262144 57344 65536 0x107041e041c1079041c1078107041e7041c21078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
