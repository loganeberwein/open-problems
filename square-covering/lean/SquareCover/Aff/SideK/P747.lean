import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2157 : run (boxR T) 60 589824 1507328 65536 65536 86016 90112 0xe1e10210827827083243201c39c8203901c80e702409e40907204c3824204c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2158 : run (boxR T) 60 720896 1441792 65536 131072 81920 90112 0x107041e041c107904c13820c39070830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2159 : run (boxR T) 60 917504 1179648 131072 131072 81920 90112 0x132080e409c9010727030e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2160 : run (boxR T) 60 851968 1441792 65536 131072 81920 90112 0x1030e7040c9e041c107904c13820c39070830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
