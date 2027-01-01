import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2635 : run (boxR T) 60 1769472 655360 65536 131072 139264 147456 0x3041e004e409c04e080e4c0e0c0c90279079083041e790c10781070804e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2636 : run (boxR T) 60 1638400 851968 65536 65536 139264 143360 0x10708421e08421c390430e01c9c210878210870e70c8243209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
