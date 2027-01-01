import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1266 : run (boxS T true true) 60 4349952 8404992 73728 147456 0 4096 0x41c10790c13830e04c139070c381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1267 : run (boxS T true true) 60 4276224 8404992 147456 147456 4096 8192 0x1030e7020908278082421e404e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1268 : run (boxS T true true) 60 4276224 8699904 147456 147456 0 4096 0x41c10790107041e7020908278107010780902724041e02409c9e40824209e041c041e02409c9013809027279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
