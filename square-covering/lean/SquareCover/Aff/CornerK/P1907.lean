import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5041 : run (boxR T) 60 1179648 1703936 131072 131072 385024 393216 0x304e0c1079041c138107041e704c107809027080e42039e43041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5042 : run (boxR T) 60 1179648 1966080 131072 131072 385024 393216 0xe0c390383041e70c1078107080e42039e410827080e4209e02409c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5043 : run (boxR T) 60 1441792 1835008 131072 262144 385024 393216 0x1070824209e08430e0c079c2090c10878301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
