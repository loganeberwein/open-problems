import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2733 : run (boxR T) 60 720896 131072 65536 131072 434176 442368 0x87209082430e0c139c070e0c3904c3810270e7820c90c0878301e70380e4108270e0209c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2734 : run (boxR T) 60 655360 393216 131072 131072 434176 442368 0x701e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2735 : run (boxR T) 60 917504 262144 131072 262144 434176 442368 0x210c38301e70321e013804e430e0c39c0827041e024209c0827902093830824e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2736 : run (boxR T) 60 786432 786432 262144 262144 434176 442368 0xb082e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
