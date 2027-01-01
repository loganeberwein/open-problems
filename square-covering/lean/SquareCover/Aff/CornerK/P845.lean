import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2256 : run (boxR T) 60 2031616 655360 65536 131072 98304 106496 0x2100e0c39c0c3832780c872430e04c139c0c872104c1381304e7804c09382130e7021304e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2257 : run (boxR T) 60 1900544 917504 65536 131072 98304 106496 0xe00e4c0c939070c0c393830e130c84e409e04c13807021e41c107009e01c079080e790c3830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
