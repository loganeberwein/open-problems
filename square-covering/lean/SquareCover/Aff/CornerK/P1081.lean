import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2897 : run (boxR T) 60 393216 917504 131072 131072 180224 188416 0x30e01c0790420c39c10830e7821070841e70c80701e410830e700c39e0841c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2898 : run (boxR T) 60 655360 262144 131072 262144 180224 188416 0x3210704e04c39041c3830e70c8243209e0c38324070e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2899 : run (boxR T) 60 917504 131072 131072 131072 180224 188416 0x4e0c10790c383041e70241c09027820c9083270e4302409e02409c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
