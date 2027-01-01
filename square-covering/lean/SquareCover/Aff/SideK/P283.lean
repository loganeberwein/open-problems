import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p819 : run (boxS T true true) 60 4276224 4866048 147456 147456 16384 24576 0x107010780824209e402409e020908279e041c0824209e0209082790209082780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p820 : run (boxS T true true) 60 4276224 5160960 147456 147456 16384 24576 0x1070107802409e4041e00908279e041c0824209e0209082790209082780824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p821 : run (boxS T true true) 60 4571136 5013504 147456 294912 16384 24576 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
