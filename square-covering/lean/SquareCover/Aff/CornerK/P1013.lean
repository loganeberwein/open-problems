import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2708 : run (boxR T) 60 1703936 917504 131072 131072 147456 155648 0x701e0c390c1380907080e41e70c1078107080e42039e403907038324039e0c38420c139c20390c039382107020c139e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2709 : run (boxR T) 60 1966080 786432 131072 262144 147456 155648 0x20390270c38301e40e0c39e041c1087b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2710 : run (boxR T) 60 131072 1310720 131072 262144 147456 155648 0x701e024c09390c382701c0780c393030e4e430e09e041c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
