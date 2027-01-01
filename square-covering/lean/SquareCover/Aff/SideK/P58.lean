import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p171 : run (boxS T true false) 60 4460544 3702784 36864 32768 20480 22528 0x30e0c3907041e0c383241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p172 : run (boxS T true false) 60 4460544 3768320 36864 32768 20480 22528 0x13041e04c10790c3830e7041c1078107041e410704e04c39e04c10783041e430e0c39c107041e041c107904c38130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
