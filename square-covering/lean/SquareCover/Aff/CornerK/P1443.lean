import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3846 : run (boxR T) 60 655360 131072 131072 131072 294912 303104 0x107041e041c1079041c107810704e7041c13810704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3847 : run (boxR T) 60 589824 393216 65536 131072 294912 303104 0x2090827082421e0824209c2107908241c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3848 : run (boxR T) 60 720896 393216 65536 131072 294912 303104 0x130e0c390c3830e70c3830e43209e0c3830e4320c9c320c9082790824209c2090878209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
