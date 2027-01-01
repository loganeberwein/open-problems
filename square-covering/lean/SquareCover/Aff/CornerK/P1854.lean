import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4897 : run (boxR T) 60 1114112 917504 65536 131072 376832 385024 0x209087080e42039e03830e420c39c30e0c390c3830e79041c0902782039080e70c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4898 : run (boxR T) 60 1245184 917504 65536 131072 376832 385024 0x20c390827082421e08241c2090279041c1380702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4899 : run (boxR T) 60 1441792 655360 131072 131072 376832 385024 0x30e0c3901c3830e70c80e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
