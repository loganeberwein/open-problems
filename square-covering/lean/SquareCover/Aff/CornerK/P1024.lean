import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2739 : run (boxR T) 60 1507328 1900544 65536 65536 147456 155648 0x9027083041e40e0c39e0c1078090270e430e041c9c20c90879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2740 : run (boxR T) 60 1507328 2031616 65536 65536 147456 155648 0x9027038070841e40e04c1079e0102780900e70e40241e00e409c1079c08720c9084c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2741 : run (boxR T) 60 1703936 1179648 131072 131072 147456 155648 0xe0c3903830e70c1078107080e42039e43041e041c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
