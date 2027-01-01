import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5411 : run (boxR T) 60 196608 131072 65536 131072 434176 442368 0x103827084301e09e041c1082790c3830e40e039c304e0c0790c3830e782090c380701e70c380e430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5412 : run (boxR T) 60 65536 393216 65536 131072 434176 442368 0x902702409e04209c30e00790c383041e7902409c09027820908270c383041e430e0c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
