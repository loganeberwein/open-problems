import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5254 : run (boxR T) 60 196608 393216 65536 131072 417792 425984 0x30e10c3830e70c3824320c9e043209c209080e790c832420c39c2090c3830e7830e0c390c3830e7082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5255 : run (boxR T) 60 327680 131072 65536 131072 417792 425984 0x320c9087030e421e0c3830e41c2090279041c1078102702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
