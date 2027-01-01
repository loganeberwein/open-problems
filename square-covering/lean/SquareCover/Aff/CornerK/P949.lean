import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2543 : run (boxR T) 60 1507328 655360 65536 131072 131072 139264 0x87210c381304e701304e04c39e01304e0c39c0c3830e790c80830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2544 : run (boxR T) 60 1441792 917504 131072 131072 131072 139264 0x32090c827041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2545 : run (boxR T) 60 1703936 131072 131072 131072 131072 139264 0x3900e708421e041c824107209c07900e409c2108781070e70c3830e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
