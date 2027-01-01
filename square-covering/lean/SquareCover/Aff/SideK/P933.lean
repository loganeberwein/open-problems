import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2694 : run (boxR T) 60 1572864 524288 524288 524288 409600 417792 0x130e0b04c0783041ee02421c090782c130e3b08107021ec0c3b813082409e0b0824209c0c8327809303830e4039eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2695 : run (boxR T) 60 262144 1310720 262144 262144 409600 417792 0xe0c10790383041e7041c383241070e0c9e03830e40e0c39c1070e0c904c3827b041c381070ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
