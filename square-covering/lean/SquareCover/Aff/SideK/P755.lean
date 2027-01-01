import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2182 : run (boxR T) 60 393216 786432 131072 262144 90112 98304 0x7041e0107904209c13809082702409e7041e0824209c8209082704e413208241c9c103830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2183 : run (boxR T) 60 655360 262144 131072 262144 90112 98304 0xc90c3830e70824301e0c9e0304e42030e0c39c9c1304e04c139080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2184 : run (boxR T) 60 917504 262144 131072 262144 90112 98304 0xc3830e7080e430e0c39e040701e01c08279c10209c08278082702039e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
