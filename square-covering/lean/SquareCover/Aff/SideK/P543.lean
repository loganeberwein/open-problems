import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1569 : run (boxS T true true) 60 8110080 6193152 147456 294912 16384 24576 0x10702409e02409c041e041c107901078107041e79041c09027809027010781070421e4041e041c210879e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1570 : run (boxS T true true) 60 7815168 6782976 147456 294912 16384 24576 0x2090827041e041c841321c10790383242041c9c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
