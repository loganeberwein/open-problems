import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2164 : run (boxR T) 60 1245184 917504 65536 131072 90112 98304 0x10704209e0107900780e420139c3201c903820930e7810c383270382413041e01c10879e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2165 : run (boxR T) 60 1441792 655360 131072 131072 90112 98304 0x32032409c39081070e704c10783041e43041e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2166 : run (boxR T) 60 1376256 917504 65536 131072 90112 98304 0x301e090c3830e41c3209078321030e70430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
