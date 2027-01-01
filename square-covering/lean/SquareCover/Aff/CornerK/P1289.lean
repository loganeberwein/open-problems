import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3454 : run (boxR T) 60 851968 917504 65536 131072 262144 270336 0x2108270409e041c21038790c078240e0c39c30e0c90810704e781087038243041e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3455 : run (boxR T) 60 983040 917504 65536 131072 262144 270336 0x70421e03903841c30e1082780701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3456 : run (boxR T) 60 1179648 262144 131072 262144 262144 270336 0x2090380e70c3830e43021e0c39e0380e4301e0c39c070824209e0c210827904209c20908278108270824209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
