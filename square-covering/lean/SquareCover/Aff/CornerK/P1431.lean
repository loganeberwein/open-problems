import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3818 : run (boxR T) 60 1114112 1179648 65536 131072 286720 294912 0x130e0c3830e409c090790c8130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3819 : run (boxR T) 60 1245184 1179648 65536 131072 286720 294912 0x20c390270241e041c138070421e430e0c1079c130e01c07908130e790409c382039080e702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3820 : run (boxR T) 60 1114112 1441792 65536 131072 286720 294912 0x1027041e0c107908240c9c10278210c8270409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
