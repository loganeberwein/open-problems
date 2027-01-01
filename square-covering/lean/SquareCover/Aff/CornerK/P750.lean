import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2001 : run (boxR T) 60 1638400 131072 65536 131072 73728 81920 0x10209c082780870209e70403827030e039e0209c08279e00701e01c079c1021c082780701e79041c107813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2002 : run (boxR T) 60 1769472 131072 65536 131072 73728 81920 0x4c138304e70130421e041c1079e030e0c079c01c0780701e790c138304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
