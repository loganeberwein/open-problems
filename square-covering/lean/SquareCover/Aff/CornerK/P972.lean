import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2604 : run (boxR T) 60 1769472 1900544 65536 65536 131072 135168 0x210870e0c3903840e0c9c078108704e70c830e40701e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2605 : run (boxR T) 60 1769472 1900544 65536 65536 135168 139264 0x3041e041c0902790c3810708324209e7001e40139c10c878070e4203900e7041e0841c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
