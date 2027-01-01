import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4448 : run (boxR T) 60 1179648 262144 131072 262144 335872 344064 0x30e0c90c827080e4209e0824320c9c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4449 : run (boxR T) 60 1441792 262144 131072 262144 335872 344064 0x130e0c390c3830e70c3830e430e0c39e0c3830e42090827009e084209c08279c320c9021c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4450 : run (boxR T) 60 1179648 786432 131072 262144 335872 344064 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c80e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
