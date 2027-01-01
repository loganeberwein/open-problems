import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4768 : run (boxR T) 60 1376256 1245184 65536 65536 364544 368640 0x20907082421e041c07901c209078304e708430e039c30e0c390c8278108708421e420907041e08241c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4769 : run (boxR T) 60 1507328 1179648 65536 131072 360448 368640 0x30e0908270c1381304e40e09e0382409c30e0c3903830e79040e1c0e0390c83278209082703830e40e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
