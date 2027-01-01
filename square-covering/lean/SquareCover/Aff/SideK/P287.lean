import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p830 : run (boxS T true true) 60 3981312 6635520 147456 147456 16384 24576 0x32041c901c810727041e041c8102724107202409c9c010790041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p831 : run (boxS T true true) 60 3981312 6930432 147456 147456 16384 24576 0x2041c90c810727041e041c8107241072041c9c010790041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p832 : run (boxS T true true) 60 4276224 6193152 147456 294912 16384 24576 0x107041e041c002790024209e79041c1001e78107010780824209e40409e020908279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
