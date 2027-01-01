import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1998 : run (boxR T) 60 1507328 720896 65536 65536 73728 77824 0x3827030e09e01c079004e7030e1c0c38780701e40e030e4c0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1999 : run (boxR T) 60 1507328 720896 65536 65536 77824 81920 0xc393038324e04c139070c3824c30e0938100e7040c39e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2000 : run (boxR T) 60 1441792 917504 131072 131072 73728 81920 0x30e01c07900701e1c101c878107041e70c090278070e4108708240720079e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
