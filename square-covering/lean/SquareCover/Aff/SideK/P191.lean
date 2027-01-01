import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p555 : run (boxS T true false) 60 5087232 3801088 73728 131072 20480 24576 0x30e0c39c01c0780701e790c3830e40e039c30e0c390c3830e7830e0c390c3830e70c1383041e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p556 : run (boxS T true false) 60 5234688 3801088 73728 131072 20480 24576 0xe0c39c0c3830e79041c203907809070c3830e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p557 : run (boxS T true false) 60 5160960 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
