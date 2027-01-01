import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3137 : run (boxR T) 60 131072 1703936 131072 131072 221184 229376 0x2130e04c390c07830e7041c0e0390c380e78308421e40e09038270c380e43041e039e0421c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3138 : run (boxR T) 60 131072 1966080 131072 131072 221184 229376 0x107041e01c090279041c2138107084e708241c1078107041e41070840e1e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
