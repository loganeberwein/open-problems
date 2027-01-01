import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1272 : run (boxS T true true) 60 4276224 8994816 147456 147456 0 4096 0x41c10790107041e7020908278107010780902724041e02409c9e40824209e041c041e02409c90107809027279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1273 : run (boxS T true true) 60 4276224 8994816 147456 147456 4096 8192 0x107009082780824209e40824209e020908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
