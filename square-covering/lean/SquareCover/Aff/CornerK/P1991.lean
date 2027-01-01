import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5258 : run (boxR T) 60 458752 393216 65536 131072 417792 425984 0x704209e041c1082790824209c20908782090827082409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5259 : run (boxR T) 60 65536 589824 65536 65536 417792 425984 0x1321082703830e4209e00e4209c30e0c39080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5260 : run (boxR T) 60 65536 720896 65536 65536 417792 425984 0x301e0c0790c20907809308241e70c078070e42130e0c39e01c38070e420907084e0824c39c0704e0c90c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
