import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2047 : run (boxR T) 60 950272 1376256 32768 65536 77824 81920 0x10720c139024c8107272007824041e039c041c901327901072404c9c3813024e0107904c8070409e701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2048 : run (boxR T) 60 1015808 1376256 32768 65536 77824 81920 0x8404e09e1004e0390278300e1e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
