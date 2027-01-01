import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2757 : run (boxR T) 60 1114112 655360 65536 131072 155648 163840 0x1304e04c0939304c1380930e4e0824c213830e4039c30e0c390830e790c827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2758 : run (boxR T) 60 1245184 655360 65536 131072 155648 163840 0xe108701381304e41e04c093820930824e41c0930824e0830e4c20c9393908421c1078130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2759 : run (boxR T) 60 1114112 917504 65536 131072 155648 163840 0x320900c383270321e1c3827 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2760 : run (boxR T) 60 1245184 851968 65536 65536 155648 159744 0x1030e0c39c0c3832780c3872700c8721e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
