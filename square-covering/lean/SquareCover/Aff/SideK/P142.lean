import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p422 : run (boxS T true false) 60 5013504 2359296 294912 262144 24576 32768 0x130e04c3907041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p423 : run (boxS T true false) 60 4866048 2883584 147456 262144 24576 32768 0x1304e04c1390870c8241e04c38130e41c2107904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p424 : run (boxS T true false) 60 5160960 2752512 147456 131072 24576 32768 0x30e0c907041e0c83241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p425 : run (boxS T true false) 60 5160960 3014656 147456 131072 24576 28672 0x107041e041c10790c1078107041e7041c1078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p426 : run (boxS T true false) 60 5160960 3014656 147456 131072 28672 32768 0x304e04c10790c3830e7041c1078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
