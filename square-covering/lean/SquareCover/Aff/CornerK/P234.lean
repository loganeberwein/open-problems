import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p633 : run (boxS T true false) 60 5529600 3014656 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79042039c203903830e7830e0c390c3830e70c3830e407041e009c090279e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p634 : run (boxS T true false) 60 5455872 3014656 147456 131072 4096 8192 0x30e0c390c07807042039e70c07807042039e4107041e080e409c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
