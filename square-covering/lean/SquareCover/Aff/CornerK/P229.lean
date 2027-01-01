import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p615 : run (boxS T true false) 60 5308416 1572864 589824 524288 57344 65536 0x30e0c390708241e040701e1c01c0787b04c3801c0878700387030e1e1ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p616 : run (boxS T true false) 60 6193152 1572864 294912 524288 57344 65536 0x30e0c390c3830e70c3830e430e0c39e0209c83240701e1c101c0787b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p617 : run (boxS T true false) 60 6782976 1572864 294912 524288 57344 65536 0x1070380e4209e043030e01c079e00380e79c01e0c0790824320c9c320c90782090c83270c84e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
