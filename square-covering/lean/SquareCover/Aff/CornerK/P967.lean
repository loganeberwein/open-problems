import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2590 : run (boxR T) 60 1769472 1376256 65536 65536 131072 139264 0xe041c0902790c07810702409e702409c13830e40908270e0c39e08421c3832421070e0c9c3210879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2591 : run (boxR T) 60 1769472 1507328 65536 65536 131072 139264 0x3041e041c209082790c10781070824209e700e409c10781070e409027041e041c39e08421c38324210870e0c9c3210c879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
