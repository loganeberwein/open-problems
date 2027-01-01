import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3431 : run (boxR T) 60 458752 917504 65536 131072 262144 270336 0x13041e04c1390c383270c3830e40e09e0c13830e4320c9c30e0c39082790c824209c20907820908270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3432 : run (boxR T) 60 655360 131072 131072 131072 262144 270336 0x70e024209c090279041c382090827041e70c381070e4320c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3433 : run (boxR T) 60 655360 393216 131072 131072 262144 270336 0x90704e08241c107904c380902702409e70c381070e430e041c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
