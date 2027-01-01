import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p898 : run (boxS T true true) 60 2949120 5308416 589824 589824 32768 40960 0x10272082421c9024209c82108727041e0824209c821324209082721c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p899 : run (boxS T true true) 60 2949120 6488064 589824 589824 32768 40960 0x107041e041c9041c107810727041e041c10781027241072024209c9c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
