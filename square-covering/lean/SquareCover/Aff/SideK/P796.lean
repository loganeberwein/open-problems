import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2303 : run (boxR T) 60 1114112 1900544 65536 65536 106496 114688 0x2090270241e0824209c81087024e40932082409c39c10830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2304 : run (boxR T) 60 1114112 2031616 65536 65536 106496 114688 0x90270e0421c1390c82090272708241e0c107801e4108720c10879c20c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
