import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1896 : run (boxS T true true) 60 5898240 5898240 1179648 1179648 57344 65536 0x1087204cb0e0830ec0e0c3bb0c3830e0c3b0c380701eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1897 : run (boxS T true true) 60 5308416 8257536 589824 1179648 57344 65536 0x107041e0830e4c20c3907b041c107820c907041ee08c23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1898 : run (boxS T true true) 60 6488064 7667712 589824 589824 57344 65536 0x209027041e041c3b08e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1899 : run (boxS T true true) 60 6193152 8847360 294912 589824 57344 65536 0x107041e0830e4c20c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1900 : run (boxS T true true) 60 6782976 8552448 294912 294912 57344 65536 0x703832409e0804e409c107210879013813270830e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
