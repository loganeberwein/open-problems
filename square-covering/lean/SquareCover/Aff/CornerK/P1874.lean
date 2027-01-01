import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4948 : run (boxR T) 60 1507328 1441792 65536 131072 376832 385024 0x3041e041c10827901c21082781070240e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4949 : run (boxR T) 60 1114112 1638400 65536 65536 376832 380928 0x3041e041c203902790c13810702409e702409c210878209087041e41070841e0841c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4950 : run (boxR T) 60 1114112 1638400 65536 65536 380928 385024 0x2039080e70c383041e40e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
