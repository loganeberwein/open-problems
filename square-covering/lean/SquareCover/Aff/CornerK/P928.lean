import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2484 : run (boxR T) 60 327680 1900544 65536 65536 126976 131072 0xe0c39007801e702420c39c382039038270e43209082720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2485 : run (boxR T) 60 327680 2031616 65536 65536 122880 131072 0x7080e430e009c0279e0421c01e010827902039c20908327808270824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2486 : run (boxR T) 60 458752 1966080 65536 131072 122880 131072 0x301e021c10879030e4c0c393813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
