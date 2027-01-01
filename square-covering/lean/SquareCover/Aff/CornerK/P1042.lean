import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2787 : run (boxR T) 60 1245184 1376256 65536 65536 155648 163840 0x21020c39c0c38301e780c38070e70070e0c9e70401c3830e70321e0c39e0830e40c383270e09c20c390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2788 : run (boxR T) 60 1245184 1507328 65536 65536 155648 163840 0x210870e01c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2789 : run (boxR T) 60 1376256 1179648 65536 131072 155648 163840 0x21070382409e02409c0084e4e009381304e4c2130e0c079390879041c0902782039080e708243209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
