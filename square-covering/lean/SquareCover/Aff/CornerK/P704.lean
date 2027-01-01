import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1880 : run (boxR T) 60 1245184 196608 65536 65536 65536 73728 0x1304e0c13907041c3813041e4321e0c38301e41c3041e01c079079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1881 : run (boxR T) 60 1179648 393216 131072 131072 65536 73728 0x10704c84321e041c10790430e0c9c10721041c878107041e70241c2090878209087032409e41070841e08421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
