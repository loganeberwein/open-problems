import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3658 : run (boxR T) 60 196608 1179648 65536 131072 278528 286720 0x2090270382420c39e0824209c20903827904c1380e09070c3830e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3659 : run (boxR T) 60 65536 1441792 65536 131072 278528 286720 0x20908270841e082421c107908240e09c210c3830e7810827040e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3660 : run (boxR T) 60 196608 1376256 65536 65536 278528 286720 0x30e0c3908270824209e0c8324209c2090879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
