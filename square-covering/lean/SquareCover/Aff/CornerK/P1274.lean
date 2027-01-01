import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3407 : run (boxR T) 60 720896 1179648 65536 131072 253952 262144 0x107084209e0c107901c10783041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3408 : run (boxR T) 60 589824 1376256 65536 65536 253952 258048 0x30e090827024209e08421c2090382790093813084e70409c380908327009e4130e0832409c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3409 : run (boxR T) 60 589824 1376256 65536 65536 258048 262144 0x130e0241c09079080e7083240c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3410 : run (boxR T) 60 589824 1507328 65536 65536 253952 262144 0x20901c38082701e70824320c39e0824082701e01c9c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
