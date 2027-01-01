import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3996 : run (boxR T) 60 1638400 65536 65536 65536 303104 311296 0x1070e041c07904321c078107041e70c830e430e0c39e0c3830e4107041e0c39c30e0c39041c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3997 : run (boxR T) 60 1638400 196608 65536 65536 303104 311296 0x320c390c3830e7082420c9e0382430e039c320390c830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
