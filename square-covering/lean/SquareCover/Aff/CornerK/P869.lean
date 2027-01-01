import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2321 : run (boxR T) 60 2031616 720896 65536 65536 106496 114688 0x1030e0c39c0c387870107843041e09e0c079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2322 : run (boxR T) 60 1966080 917504 131072 131072 106496 114688 0x107010784041e1e04c139041c041e1010787830e7010724041c9c380e039070c8304e409e4041c90107272041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
