import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5241 : run (boxR T) 60 917504 1310720 131072 262144 409600 417792 0x30e0c3903830e70c380e4304e0c39e0824209c0e0c0790827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5242 : run (boxR T) 60 655360 1703936 131072 131072 409600 417792 0x107041e04c20902790c13830e701c380c9080e70240c9e410702409e080e4c0e0c39080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5243 : run (boxR T) 60 655360 1966080 131072 131072 409600 417792 0x30e0c107901c380270409e704c1078107082409e43041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
