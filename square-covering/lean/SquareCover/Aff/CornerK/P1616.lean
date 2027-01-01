import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4284 : run (boxR T) 60 196608 2031616 65536 65536 319488 327680 0x30e0c390c38070e70c3830e430e0c39e04c381070e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4285 : run (boxR T) 60 327680 1703936 65536 131072 319488 327680 0x30e0c3908270c830e4209e0c3830e4320c39c30e0c390832790824209c209027820908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
