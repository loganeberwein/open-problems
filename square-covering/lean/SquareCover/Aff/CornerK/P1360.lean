import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3639 : run (boxR T) 60 1114112 131072 65536 131072 278528 286720 0x107041e0824209c1079032420c9c2090827830e090c3830e7082420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3640 : run (boxR T) 60 1245184 131072 65536 131072 278528 286720 0x2090c380e70c824320c39e04209c209082790c3830e430e0c39c30e0c390c830e7830e0903830e70c382430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
