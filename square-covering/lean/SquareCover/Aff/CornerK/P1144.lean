import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3059 : run (boxR T) 60 393216 262144 131072 262144 212992 221184 0x30e0c3903830e70c13813041e430e01c090279e01c0781304e4070e09c027009e04c09027904c1383041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3060 : run (boxR T) 60 131072 655360 131072 131072 212992 221184 0x20908270824209e0824209c090790241c2090278209087041e7080e421c30e0907820930824e421087041e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
