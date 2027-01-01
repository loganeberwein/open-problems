import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p719 : run (boxS T true true) 60 4423680 3833856 294912 294912 16384 24576 0x1304e04c13902704c1304e04c139082781304c1383024e4209e40e0139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p720 : run (boxS T true true) 60 4276224 4276224 147456 147456 16384 20480 0xc390107041e702090827830807242041c9e40824209e041c32041c90c813279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p721 : run (boxS T true true) 60 4276224 4276224 147456 147456 20480 24576 0x1070209082780824209e40824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
