import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5281 : run (boxR T) 60 1179648 786432 131072 262144 417792 425984 0x1082704209e0c38070e410701e041c079c2090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5282 : run (boxR T) 60 1376256 655360 65536 131072 417792 425984 0x1082701e041c079041c07807241304e04c1079c21041c0780727807209041c107810701e7040721e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5283 : run (boxR T) 60 1507328 589824 65536 65536 417792 425984 0x2039082704c107813041e4209e0c13813041e4209c107041e041c0790138304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
