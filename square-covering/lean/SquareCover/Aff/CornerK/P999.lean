import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2671 : run (boxR T) 60 1638400 1638400 65536 65536 139264 143360 0x902708421e08421c3902409c210878210870e70c38243209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2672 : run (boxR T) 60 1638400 1638400 65536 65536 143360 147456 0xe0c1079009c027813041e704c0902781070e402702409e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2673 : run (boxR T) 60 1638400 1769472 65536 65536 139264 143360 0x902708421e08421c390241c210878210870e70c824320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
