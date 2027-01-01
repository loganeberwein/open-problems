import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4799 : run (boxR T) 60 1179648 131072 131072 131072 368640 376832 0x301e01c390824209c1080e78209082704209e7041c3830e410c870e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4800 : run (boxR T) 60 1179648 393216 131072 131072 368640 376832 0x130241e02409c2090790c1380907041e70841c107810704e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4801 : run (boxR T) 60 1441792 131072 131072 131072 368640 376832 0x2093082409e0824c209082790c3830e70824209c082780827021e43024e04c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
