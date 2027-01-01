import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2199 : run (boxR T) 60 622592 1671168 32768 32768 94208 98304 0x38421e10093801e7082409c82090c8270e4320324c9e021087041e009027908242039c1027808702409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2200 : run (boxR T) 60 589824 1769472 65536 65536 90112 94208 0x10078708243209c10780870824209e43201c90c8107272080e42039c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
