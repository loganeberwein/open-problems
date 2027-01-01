import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p830 : run (boxS T true false) 60 9142272 2621440 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p831 : run (boxS T true false) 60 5013504 2359296 294912 262144 49152 57344 0x130e04c390870c8241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p832 : run (boxS T true false) 60 5013504 2883584 294912 262144 49152 57344 0x1070840e039e041c108279041c0e0907810708241e70c3830e4320c9c30e0c907830e0c390c83270c83241e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
