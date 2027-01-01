import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p609 : run (boxS T true false) 60 9142272 1572864 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p610 : run (boxS T true false) 60 5308416 1572864 589824 524288 49152 57344 0x30e0c907041e04c3b04c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p611 : run (boxS T true false) 60 6488064 1572864 589824 524288 49152 57344 0x2090703830e42039e040700e039e0c038279c0e0390824c81327b0c3830e430e0c39c30e0c390c83278320c90704ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
