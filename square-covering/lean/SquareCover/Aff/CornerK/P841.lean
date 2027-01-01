import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2243 : run (boxR T) 60 1638400 393216 65536 131072 98304 106496 0x30e0c3930c3830e4e0c3830e41c30e0c390279080727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2244 : run (boxR T) 60 1769472 393216 65536 131072 98304 106496 0x1320c090790870c3830e4e0c3830e4c1070e04c107904c87908421c0781070c84321e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2245 : run (boxR T) 60 1900544 65536 65536 65536 98304 106496 0x13041e04c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2246 : run (boxR T) 60 1900544 196608 65536 65536 98304 102400 0x827030e039e0209c0827907030e0c39c0c3830e7803827030e0c39e40139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
