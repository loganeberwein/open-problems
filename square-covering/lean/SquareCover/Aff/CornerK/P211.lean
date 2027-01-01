import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p566 : run (boxS T true false) 60 7372800 1310720 294912 262144 8192 16384 0x30e041c10790c0278107042039e70c102781070420c39e40908270824209e080e40e0c39c0e0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p567 : run (boxS T true false) 60 7372800 1835008 294912 262144 8192 16384 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
