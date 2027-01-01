import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p442 : run (boxS T true false) 60 4866048 2883584 147456 262144 32768 40960 0x10704e041c1390c832704c383241e041c13810704e4209c320c907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p443 : run (boxS T true false) 60 5160960 2752512 147456 131072 32768 40960 0xe090708241e0380e41c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p444 : run (boxS T true false) 60 5160960 3014656 147456 131072 32768 40960 0x30e0c390c3830e704c107813041e430e0c39e0c38304e430e0c39c13041e041c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
