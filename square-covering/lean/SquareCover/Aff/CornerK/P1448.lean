import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3860 : run (boxR T) 60 720896 917504 65536 131072 294912 303104 0x8270409e041c1082790824209c30e0390c3830e78108270380e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3861 : run (boxR T) 60 917504 655360 131072 131072 294912 303104 0x70e01c1390c107813041e7041c209082781070824209e42090380e70c380e430e0c39e0824209c0e0390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
