import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2677 : run (boxR T) 60 1638400 1900544 65536 65536 139264 143360 0x9027038240e1e0c8421c07902409c08782130e7041c3830e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2678 : run (boxR T) 60 1638400 1900544 65536 65536 143360 147456 0x20c1079083041e70c0902782108704e41070241e0421c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
