import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1310 : run (boxS T true true) 60 8110080 4423680 147456 294912 24576 32768 0x32041c090041e7904c38130804e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1311 : run (boxS T true true) 60 8847360 2949120 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1312 : run (boxS T true true) 60 8552448 3833856 294912 294912 24576 32768 0x107082409e041c1079013830e70813241e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1313 : run (boxS T true true) 60 8404992 4423680 147456 294912 24576 32768 0x1010727041e041c8107241072041c9c1079041c138132041c390704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1314 : run (boxS T true true) 60 8626176 4202496 73728 73728 24576 28672 0x1070241e041c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
