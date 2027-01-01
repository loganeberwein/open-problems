import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3908 : run (boxR T) 60 65536 1900544 65536 65536 294912 303104 0x30e0c390c3830e70c3830e4301e0c079e0c3830e430e0c39c30e0c390c10783041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3909 : run (boxR T) 60 65536 2031616 65536 65536 294912 303104 0x130e04c390c3830e70c3830e430e0c39e041c381070e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
