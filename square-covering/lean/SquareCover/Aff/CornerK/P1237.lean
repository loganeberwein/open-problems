import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3308 : run (boxR T) 60 458752 1245184 65536 65536 245760 249856 0x30421e0c079041c209381070824e704c38130241e41304209e041c1080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3309 : run (boxR T) 60 458752 1245184 65536 65536 249856 253952 0x3041e0841c107904209c1082780908270241e70421c078130e40827041e021c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
