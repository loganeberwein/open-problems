import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4628 : run (boxR T) 60 1507328 983040 65536 65536 352256 360448 0xe0c10790383041e7041c1078070e4107041e041c39e041c3830e41070e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4629 : run (boxR T) 60 1703936 131072 131072 131072 352256 360448 0x30e04c09390c3830e70824c20908278209303824209e430e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4630 : run (boxR T) 60 1638400 393216 65536 131072 352256 360448 0x3041e041c20c390827900e039c3810c832702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
