import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3684 : run (boxR T) 60 65536 2031616 65536 65536 282624 286720 0x320c9082704e0c8324209c0907904c38130e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3685 : run (boxR T) 60 196608 1900544 65536 65536 278528 282624 0x3040e039e0c03879043209c20c90827808270c824209e70c8324209c093820908270824e4130e0824c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3686 : run (boxR T) 60 163840 1900544 32768 65536 282624 286720 0x2090704e0c8324209c13904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
