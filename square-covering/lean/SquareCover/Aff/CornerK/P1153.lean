import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3083 : run (boxR T) 60 196608 1245184 65536 65536 212992 221184 0x1082704209e084209c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3084 : run (boxR T) 60 131072 1441792 131072 131072 212992 221184 0x7041e041c39041c1078107041e70c13830e4070e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3085 : run (boxR T) 60 393216 1179648 131072 131072 212992 221184 0x209082704209e08241c0908279041c107810702409e70409c10827810827024209e410700e409e0824209c0e03908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
