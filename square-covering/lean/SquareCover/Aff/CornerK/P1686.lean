import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4462 : run (boxR T) 60 1966080 917504 131072 131072 335872 344064 0x30e0c090790c383041e7041c2039080e7820908270824209e4107080e42039e0824209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4463 : run (boxR T) 60 131072 1179648 131072 131072 335872 344064 0x7041e01c10790824209c210782090c8704e704c38130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4464 : run (boxR T) 60 131072 1441792 131072 131072 335872 344064 0x1304e041c1390c38301e70c0827830209e40907041e08241c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
