import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2041 : run (boxR T) 60 589824 720896 65536 65536 73728 81920 0x7201c079041c8107041e7201078041e407041e01079c132041c90107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2042 : run (boxR T) 60 720896 655360 65536 131072 73728 81920 0x4041e1e0904c041e1080e78301e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2043 : run (boxR T) 60 655360 917504 131072 131072 73728 81920 0x1070824209c2090278070824209e42090c3830e7203840e1c320c390c807279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
