import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p260 : run (boxS T true false) 60 2654208 3932160 294912 262144 8192 16384 0x27009e030e0c39c0c3830e79041c1078107041e7020c39c0830e780c3830e7030e0c39e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p261 : run (boxS T true false) 60 3244032 3407872 294912 262144 8192 16384 0x30e0c390830e70c3830e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p262 : run (boxS T true false) 60 3244032 3932160 294912 262144 8192 16384 0x701e020c39c0830e79041c1078107041e701c027803830e7030e0c39e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
