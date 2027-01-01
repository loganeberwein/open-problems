import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5468 : run (boxR T) 60 65536 1769472 65536 65536 434176 438272 0x3041e0c390c10783041e70409c1078107024209e409027041e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5469 : run (boxR T) 60 65536 1769472 65536 65536 438272 442368 0x1070e041c1079041c38107041e70830e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5470 : run (boxR T) 60 196608 1638400 65536 65536 434176 442368 0x30e0390c380e70c107830e43041e0c39e0824209c30e0390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
