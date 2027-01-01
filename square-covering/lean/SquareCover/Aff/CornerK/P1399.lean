import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3738 : run (boxR T) 60 589824 655360 65536 131072 286720 294912 0x30e0c90c8270824209e0c8324209c2108790824209c20908782090827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3739 : run (boxR T) 60 720896 589824 65536 65536 286720 294912 0x301e0c3901c38070e704c3830e43209e0c3830e430e0c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3740 : run (boxR T) 60 720896 720896 65536 65536 286720 294912 0xe090c3830e70c3830e4304e0c39e082430e039c30e0c390c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
