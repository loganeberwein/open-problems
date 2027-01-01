import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p92 : run (boxS T true false) 60 3833856 786432 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e40380e70380e430e0c39e040e039c0e0390c380701e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p93 : run (boxS T true false) 60 4202496 65536 73728 65536 0 4096 0x380e70380e4209304e0824c0939e000e039e01c03879c01e007908240e0c39c10c3832782090c380701e70824320c9e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p94 : run (boxS T true false) 60 4202496 196608 73728 65536 0 4096 0x30e0c39 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
