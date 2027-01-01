import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4282 : run (boxR T) 60 65536 1966080 65536 131072 319488 327680 0x30e0c390c8327038242039e0c3830e430e0c39c320c90c380e790c82420c9c20908278320c390c80e70c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4283 : run (boxR T) 60 196608 1900544 65536 65536 319488 327680 0x30e0c390c3830e70c3830e4320c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
