import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1336 : run (boxS T true true) 60 8626176 4497408 73728 73728 28672 30720 0x107041e041c10790430e0c39c10c3830e7810c3830e70430e0c39e7041c81032724107201072432041c9c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1337 : run (boxS T true true) 60 8626176 4497408 73728 73728 30720 32768 0x1070824209e041c1079041c20908278107041e701072432041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
