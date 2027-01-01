import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2075 : run (boxR T) 60 1179648 393216 131072 131072 81920 90112 0x107041e041c10790830e4039c20c90c827830e10870430e039e704c82090827242107041e040c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2076 : run (boxR T) 60 1376256 131072 65536 131072 81920 90112 0x701e024209c0790c380930e41c0e0c39078320c393024e0c3830e4c320c39390270c380930e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
