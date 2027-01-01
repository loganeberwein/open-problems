import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2155 : run (boxR T) 60 589824 1376256 65536 65536 81920 90112 0x24e02108790c804e70c8090724e0830e401e1c3201390827024e0078404e1c32041c90813279024c820390270241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2156 : run (boxR T) 60 589824 1507328 65536 65536 81920 86016 0x10700e1c2090827808243209e40e10138041e70824209e032090c8107279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
