import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3500 : run (boxR T) 60 589824 1114112 65536 65536 266240 270336 0x30e0c390c209082780209e7041c10827802704209e420902708240e039e0824209c20c90380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3501 : run (boxR T) 60 589824 1245184 65536 65536 262144 270336 0x1082704041e0079e04209c10380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3502 : run (boxR T) 60 720896 1179648 65536 131072 262144 270336 0x107009e0824209c108279041c209078090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3503 : run (boxR T) 60 589824 1441792 65536 131072 262144 270336 0x907041e082420c9c0907901c107809070241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
