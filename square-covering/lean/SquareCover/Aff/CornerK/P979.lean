import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2621 : run (boxR T) 60 1179648 655360 131072 131072 139264 147456 0xc381304e7030e0c39e030e0c39c0c387901382093080e4e7030e0c9c0c8784093024e0830e4c20c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2622 : run (boxR T) 60 1179648 917504 131072 131072 139264 147456 0x1304e01390c3830e7013241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2623 : run (boxR T) 60 1376256 655360 65536 131072 139264 147456 0x70209e0209c087903830e702039c0878430e0c139e0321c8430e04c139c04c138130e790c827 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
