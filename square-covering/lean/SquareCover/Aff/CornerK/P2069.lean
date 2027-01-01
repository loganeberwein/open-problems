import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5457 : run (boxR T) 60 65536 1376256 65536 65536 434176 438272 0x13041e0c10790c10783041e702409c10781070824209e40907041e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5458 : run (boxR T) 60 65536 1376256 65536 65536 438272 442368 0x1070e041c1079041c38107041e70830e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5459 : run (boxR T) 60 65536 1507328 65536 65536 434176 438272 0x107041e0c1079041c10783041e702409c10781070824209e409027041e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
