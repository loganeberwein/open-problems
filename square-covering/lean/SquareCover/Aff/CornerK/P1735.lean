import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4592 : run (boxR T) 60 1638400 1769472 65536 65536 344064 352256 0xe0c90c38070e70824320c39e0c38070e41070e0c39c20c90c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4593 : run (boxR T) 60 1769472 1638400 65536 65536 344064 352256 0x30e04c3908270c3824209e0830e409c04e0c9038279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4594 : run (boxR T) 60 1769472 1769472 65536 65536 344064 352256 0x2090830e7032420c39e038070409e430e0c39c301e009c079024c090878210704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
