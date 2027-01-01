import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5227 : run (boxR T) 60 1769472 655360 65536 131072 409600 417792 0x209027013804e4209e0804e4209c13041e04c1079080e790409c20902780908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5228 : run (boxR T) 60 1638400 917504 65536 131072 409600 417792 0x701e01c0790407201c9c1087810827041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
