import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2742 : run (boxR T) 60 1638400 1441792 65536 131072 147456 155648 0x1080701e704201c079e0c381304e4209c30e04c139080e7908240c39c2090c3830e782090c38327080e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2743 : run (boxR T) 60 1769472 1441792 65536 131072 147456 155648 0x1080701e704201c079e0c381304e421c30e04c1390879084c210781070240e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2744 : run (boxR T) 60 1966080 1179648 131072 131072 147456 155648 0x210708241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
