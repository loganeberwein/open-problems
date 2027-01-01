import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1037 : run (boxS T true false) 60 7962624 3932160 294912 262144 8192 16384 0xc3830e7030e0c39e00c39c032790c3830e7030e0c39c0c3830e780701e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1038 : run (boxS T true false) 60 8404992 3276800 147456 131072 8192 16384 0x320c390c830e70824209e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1039 : run (boxS T true false) 60 8404992 3538944 147456 131072 8192 16384 0x320c390c830e70824209e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
