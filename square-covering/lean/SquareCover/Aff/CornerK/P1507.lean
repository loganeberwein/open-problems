import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4008 : run (boxR T) 60 1900544 196608 65536 65536 307200 311296 0x70e0c390c832430e0c39c10c3830e7810c3830e704320c9e70c383240701e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4009 : run (boxR T) 60 2031616 65536 65536 65536 303104 311296 0x30e0c1390c3830e704c13813041e430e0c39e04c1381304e430e0c39c107041e041c0e0390790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
