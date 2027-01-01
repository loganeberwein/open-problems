import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p875 : run (boxS T true true) 60 4423680 5603328 294912 294912 24576 32768 0x1c07908107041e7007001079e4024209e041c0e010790078041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p876 : run (boxS T true true) 60 3833856 6193152 294912 294912 24576 32768 0x209082720824209c90824209c820c9083270e7020908278090270824209e40824209e024209c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
