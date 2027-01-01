import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p823 : run (boxS T true false) 60 9142272 2621440 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p824 : run (boxS T true false) 60 5013504 2621440 294912 524288 40960 49152 0x10704209e041c108279041c2093810704e70c3830e4321c107830e0390704e430e0c9e0c383241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
