import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2693 : run (boxR T) 60 1441792 393216 131072 131072 147456 155648 0x107080e42039e0824209c21079041c20902782090827041e7041c38130e41070e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2694 : run (boxR T) 60 1114112 655360 65536 131072 147456 155648 0x701e01c90c3830e7030e0c39e030e0c39c0c3830e79004e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
