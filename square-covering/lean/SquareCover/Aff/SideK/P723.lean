import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2089 : run (boxR T) 60 393216 1966080 131072 131072 73728 81920 0x70824209e02090c827903840e0079c20908278070c82432041c9e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2090 : run (boxR T) 60 589824 1179648 65536 131072 73728 81920 0x10708409c0938080e409e432041c139e0c38409c301078420079e1020902780421e7908421c2090827813038041e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2091 : run (boxR T) 60 720896 1179648 65536 131072 73728 81920 0x1304e0c38409c30e102790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
