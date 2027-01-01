import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1034 : run (boxS T true false) 60 7372800 3407872 294912 262144 8192 16384 0x30e0c390c38301e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1035 : run (boxS T true false) 60 7372800 3932160 294912 262144 8192 16384 0xc3830e7030e0c39e01c0790c3830e7030e0c39c0c3830e780701e430e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1036 : run (boxS T true false) 60 7962624 3407872 294912 262144 8192 16384 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
