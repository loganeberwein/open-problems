import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2054 : run (boxR T) 60 851968 1900544 65536 65536 73728 81920 0x10704e021087908421c80702409e7200784041e039c090272041c904c821087279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2055 : run (boxR T) 60 851968 2031616 65536 65536 73728 81920 0x421e0390c10278041e701027241e021c1072010790421c8070241e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2056 : run (boxR T) 60 983040 1966080 65536 131072 73728 81920 0x1320c900727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
