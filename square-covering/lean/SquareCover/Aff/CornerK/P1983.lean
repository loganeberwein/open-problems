import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5236 : run (boxR T) 60 131072 1835008 131072 262144 409600 417792 0x1070e0c904c383270c382430e09e0c3832430e09c30e090c827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5237 : run (boxR T) 60 393216 1703936 131072 131072 409600 417792 0x10702409e080e409c209082790409c10780c90c3830e708420c9e70824209c210781070e420907041e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5238 : run (boxR T) 60 327680 1966080 65536 131072 409600 417792 0x30e0c90c383270c8421e08421c10790383240e0c9c210878210870e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
