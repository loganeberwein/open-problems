import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p839 : run (boxS T true false) 60 9142272 2621440 294912 524288 49152 57344 0x30e0c390c3830e70c13830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p840 : run (boxS T true false) 60 5013504 2359296 294912 262144 57344 65536 0x2090704e04c390c83270c383241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p841 : run (boxS T true false) 60 4866048 2883584 147456 262144 57344 65536 0x30e0c390c3830e701c38107024e4320c9e0c3830e430e0c39c1070824e041c3908790c8241c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
