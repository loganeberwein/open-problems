import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2667 : run (boxR T) 60 1638400 1376256 65536 65536 139264 147456 0x2010790c38301e70c10781070e4304039e0409c39e041c210878210870e41027021e0c39c32090c879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2668 : run (boxR T) 60 1638400 1507328 65536 65536 139264 147456 0x20c1079083041e70c0902781070e430241e041c39e0241c210878210870e410708421e08421c39c32090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
