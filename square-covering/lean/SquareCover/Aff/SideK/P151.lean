import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p450 : run (boxS T true false) 60 7372800 2621440 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p451 : run (boxS T true false) 60 7962624 2621440 294912 524288 32768 40960 0x30e0c390c3830e70c3830e430e0c39e0c3830e42039c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
