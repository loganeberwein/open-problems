import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4740 : run (boxR T) 60 393216 1835008 131072 262144 360448 368640 0x30e04c390c3830e70c3830e430e0c39e0c38107041e4107041e041c1079c30e01c079041c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4741 : run (boxR T) 60 655360 1179648 131072 131072 360448 368640 0x321070841e04c1390c3830e70841c210781304e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
