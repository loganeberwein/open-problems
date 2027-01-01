import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p457 : run (boxS T true false) 60 5160960 3014656 147456 131072 40960 49152 0x30e0c390c3830e704c10783041e430e0c39e0c3830e430e0c39c3041e04c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p458 : run (boxS T true false) 60 5603328 2359296 294912 262144 40960 49152 0x107041e041c1079041c107810704e7041c21078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
