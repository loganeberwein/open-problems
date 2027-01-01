import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4721 : run (boxR T) 60 1507328 655360 65536 131072 360448 368640 0x3041e0241c20c39080e790c1078107080e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4722 : run (boxR T) 60 1376256 851968 65536 65536 360448 368640 0x20c39080e70c107810704e430e041c39e0c10781070e43041e041c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
