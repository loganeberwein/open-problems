import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p587 : run (boxS T true false) 60 6782976 1572864 294912 524288 16384 24576 0x30e0c390c3807041e70c3807041e430e041c10279e0c38107041e4070e04209c139c0704e04c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p588 : run (boxS T true false) 60 7372800 1572864 294912 524288 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c0790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
