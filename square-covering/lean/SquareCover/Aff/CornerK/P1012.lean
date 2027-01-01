import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2706 : run (boxR T) 60 1835008 262144 262144 262144 147456 155648 0x2090827082409e0c830e41c213b02409c0e0c090790383041e780907038304e40e0c1079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2707 : run (boxR T) 60 1703936 655360 131072 131072 147456 155648 0x2039082703810700e409e40e04c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
