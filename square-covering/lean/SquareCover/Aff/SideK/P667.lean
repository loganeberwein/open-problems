import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1920 : run (boxS T true true) 60 9289728 5603328 147456 294912 57344 65536 0x107041e041c10790c3830e4107041e041c1079c30e0c39041c1078107041e7820901c0780701e708240701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1921 : run (boxS T true true) 60 8552448 6488064 294912 589824 57344 65536 0x90832701e01c8107241072041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1922 : run (boxS T true true) 60 9142272 6193152 294912 294912 57344 65536 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
