import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3910 : run (boxR T) 60 196608 1900544 65536 65536 294912 299008 0x320c907041e0c830e40c9c1079041c138107041e704c381070e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3911 : run (boxR T) 60 196608 1900544 65536 65536 299008 303104 0x107041e041c1079041c3810704e704c38130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3912 : run (boxR T) 60 163840 2031616 32768 65536 294912 299008 0x30e0c390327041e0c3830e4320c9c0c9079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
