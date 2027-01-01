import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4147 : run (boxR T) 60 1769472 655360 65536 131072 311296 319488 0x20c390832702409e0c13830e430e0c39c32041c390c8130e790832420c9c107830e0390c380e70830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4148 : run (boxR T) 60 1638400 917504 65536 131072 311296 319488 0x1070e0832420c9c1079041c3820c908327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
