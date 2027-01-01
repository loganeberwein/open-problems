import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1026 : run (boxS T true false) 60 5160960 3407872 147456 262144 8192 16384 0x30420c39e041c0390380e79080e40e0c39c20c3903830e780e0390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1027 : run (boxS T true false) 60 5013504 3932160 294912 262144 8192 16384 0xc387030e1e01c07904c1078107041e7030e1c0c38780701e41070840e0c39e00e40c39c0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
