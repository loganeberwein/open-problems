import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p386 : run (boxS T true false) 60 8257536 1572864 1179648 524288 57344 65536 0x107041e0421c1087b041c107810870430e1ee041c107810c3870430e09ec107080e41e043209c10387ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p387 : run (boxS T true false) 60 5013504 2359296 294912 262144 16384 24576 0x13204c907041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p388 : run (boxS T true false) 60 4866048 2883584 147456 262144 16384 24576 0x130e04c3907041e04c38130e41c107904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p389 : run (boxS T true false) 60 5160960 2752512 147456 131072 16384 24576 0x13204c907041e04c813241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
