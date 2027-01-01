import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4843 : run (boxR T) 60 1245184 1114112 65536 65536 368640 376832 0x30e04c390c80e70c383041e430e0c1079e0c38107041e430e041c1079c107041e041c39041c10781070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4844 : run (boxR T) 60 1245184 1245184 65536 65536 368640 372736 0x108270421e0243209c09087908241c2090878209070841e7041c0781087041e42107041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
