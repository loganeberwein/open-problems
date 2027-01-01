import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3839 : run (boxR T) 60 1703936 1835008 131072 262144 286720 294912 0x30e0908270c30e09078130824e4304e0c39e0c3830e410701e01c39c30e0c901c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3840 : run (boxR T) 60 1966080 1835008 131072 262144 286720 294912 0x100780e703832430e0c39e021c1078070e421082701e041c39c30e03901c10780701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3841 : run (boxR T) 60 131072 262144 131072 262144 294912 303104 0x30e0c390c383270c38324209e0824209c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
