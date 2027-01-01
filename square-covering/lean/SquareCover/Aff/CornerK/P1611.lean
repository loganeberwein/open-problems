import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4272 : run (boxR T) 60 1900544 983040 65536 65536 319488 327680 0x20c390832702409e041c13813024209e430e0c1079c32041c390c8130e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4273 : run (boxR T) 60 2031616 851968 65536 65536 319488 327680 0x3041e0390c107830e70c830e4320c39e08240e09c30e0390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4274 : run (boxR T) 60 2031616 983040 65536 65536 319488 327680 0xe0c90c107830e70c830e430e0c39e0c380e430e09c30e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
