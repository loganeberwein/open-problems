import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2232 : run (boxR T) 60 1441792 393216 131072 131072 98304 106496 0x30e0c3930c3830e41e0c383241c3210790078270c38324209c321078082704209e41072041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2233 : run (boxR T) 60 1179648 655360 131072 131072 98304 106496 0x2409c901327041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2234 : run (boxR T) 60 1179648 917504 131072 131072 98304 106496 0x2090072701e08430e09c09390130e4c0e0c3938130e0c102790827084e70c8430e09304e041c1030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
