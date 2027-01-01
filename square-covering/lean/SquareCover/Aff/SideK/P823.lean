import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2375 : run (boxR T) 60 2031616 655360 65536 131072 122880 131072 0x203930c381304e4e0c1383009e4c070209e00e0c39c0879009382130e790041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2376 : run (boxR T) 60 1966080 917504 131072 131072 122880 131072 0x201079030e1c078041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2377 : run (boxR T) 60 262144 1572864 262144 524288 122880 131072 0x1c07907080701e40c393030e4e039e0c20907b080701e41c01c0790781304ee041c13820908272c30e00387bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
