import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4954 : run (boxR T) 60 1114112 1900544 65536 65536 376832 380928 0x301e041c0902790c107810702409e70409c2108781087041e409027084209e08421c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4955 : run (boxR T) 60 1114112 1900544 65536 65536 380928 385024 0x2039080e70c3830409e43041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4956 : run (boxR T) 60 1114112 2031616 65536 65536 376832 385024 0x2039080e70c383041e430e0c1079e0c383041e430e0c1079c1070421e041c39041c2108781070e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
