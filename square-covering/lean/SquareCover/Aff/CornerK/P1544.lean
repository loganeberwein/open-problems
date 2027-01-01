import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4103 : run (boxR T) 60 589824 393216 65536 131072 311296 319488 0x30e0c390c383270c8324209e0c3830e4320c9c320c9082790824209c209078209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4104 : run (boxR T) 60 720896 327680 65536 65536 311296 319488 0x30e0c3908270c8324209e0c3830e4209c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
