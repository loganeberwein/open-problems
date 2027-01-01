import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4280 : run (boxR T) 60 65536 1703936 65536 131072 319488 327680 0x20908270824209e0824209c20c39080e79041c090380e78209027082430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4281 : run (boxR T) 60 196608 1703936 65536 131072 319488 327680 0x20c908270824209e0c3830e4209c20c390827908241c09078209082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
