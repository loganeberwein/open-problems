import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3131 : run (boxR T) 60 65536 1245184 65536 65536 221184 229376 0xe1087041c380e4130e039e041c210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3132 : run (boxR T) 60 196608 1179648 65536 131072 221184 229376 0x2090c3827041e04209c10790380e41c301e0c3907830e090270c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3133 : run (boxR T) 60 65536 1441792 65536 131072 221184 229376 0x30e0c390c380e7041c1078301e4107041e0c1079e08241c30e090387903840e1c1070e039041c380e7810708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
