import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1630 : run (boxS T true true) 60 7667712 4128768 589824 589824 40960 49152 0x203907007801e420139e041c2090827b0409c3810872410721c209078132107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1631 : run (boxS T true true) 60 8847360 2949120 589824 589824 40960 49152 0x107041e041c107b0824209c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1632 : run (boxS T true true) 60 8552448 4128768 294912 589824 40960 49152 0x701e0c3907041e0c382404c139c103830e79041c138107041e7041c07810701e41e041c3810704e4320c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
