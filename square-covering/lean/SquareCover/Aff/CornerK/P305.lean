import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p833 : run (boxS T true false) 60 5603328 2359296 294912 262144 49152 57344 0x3041e0c1390c3830e7041c107810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p834 : run (boxS T true false) 60 5603328 2883584 294912 262144 49152 57344 0x107041e041c1079041c107813041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p835 : run (boxS T true false) 60 6193152 2621440 294912 524288 49152 57344 0x30e0c390c3830e704c1078304e4304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
