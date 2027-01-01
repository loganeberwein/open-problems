import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4781 : run (boxR T) 60 1507328 1966080 65536 131072 360448 368640 0x10702409e080e42039c0e0c10790c383041e79041c209082782090270383041e40e0c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4782 : run (boxR T) 60 1703936 1179648 131072 131072 360448 368640 0x30e09070c82421e084c1390c380e708421c2090878107041e4130841e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
