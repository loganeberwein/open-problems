import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3113 : run (boxR T) 60 655360 655360 131072 131072 221184 229376 0x209082704e084209c390824c382093270c0827830e4087082421e0209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3114 : run (boxR T) 60 655360 917504 131072 131072 221184 229376 0x3021e0c07901c2090827807084209e70824209c3821082704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3115 : run (boxR T) 60 917504 786432 131072 262144 221184 229376 0x10270380e40e039e08240e09c0e090c20908278084209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
