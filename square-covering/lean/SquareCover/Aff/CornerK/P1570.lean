import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4165 : run (boxR T) 60 65536 1900544 65536 65536 311296 319488 0x30e0c390c3830e70c3830e4304e01c079e0c3830e430e0c39c30e0c390c07830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4166 : run (boxR T) 60 65536 2031616 65536 65536 311296 319488 0x30e0c390c3830e70c830e40e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4167 : run (boxR T) 60 196608 1900544 65536 65536 311296 319488 0x30e0c390c38130e70c3830e430e0c39e04c38130e4070e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
