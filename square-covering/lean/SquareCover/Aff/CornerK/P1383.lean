import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3696 : run (boxR T) 60 458752 1769472 65536 65536 278528 286720 0x1082708240e039e0421c209038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3697 : run (boxR T) 60 327680 1966080 65536 131072 278528 286720 0x108708240e09e041c210827908240e039c30e0c390c10380e78301e7820908270380e4301e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3698 : run (boxR T) 60 458752 1966080 65536 131072 278528 286720 0x301e0c079041c10827807041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3699 : run (boxR T) 60 589824 1114112 65536 65536 278528 286720 0x320c9082700e42039e01c38301e413204c9c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
