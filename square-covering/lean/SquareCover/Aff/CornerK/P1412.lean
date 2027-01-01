import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3771 : run (boxR T) 60 65536 1441792 65536 131072 286720 294912 0x30e0c908270824209e0c8324209c2090790380e4209c30e0c390830e782090c380e70c382430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3772 : run (boxR T) 60 196608 1376256 65536 65536 286720 294912 0x2090870e0824c390c83270c8324209e0824c3830e4320c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
