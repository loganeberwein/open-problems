import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2745 : run (boxR T) 60 1900544 1441792 65536 131072 147456 155648 0x90c380701e7043201c079e01c078093024e421c30e04c139087908241c21381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2746 : run (boxR T) 60 2031616 1441792 65536 131072 147456 155648 0x90c380701e702430e01c079e01c078093024e430e09c0701e024c09390c827908241c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
