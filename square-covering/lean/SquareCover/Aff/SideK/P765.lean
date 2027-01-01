import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2212 : run (boxR T) 60 589824 1441792 65536 131072 90112 98304 0x320241c3903272021c09078038041e4209e41070e009079c0832409c93904c8204c90270e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2213 : run (boxR T) 60 720896 1441792 65536 131072 90112 98304 0x130078421e041c10790090780421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2214 : run (boxR T) 60 917504 1310720 131072 262144 90112 98304 0x1304e0241c090790704c1380907041e409e04c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
