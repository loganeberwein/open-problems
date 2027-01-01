import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2248 : run (boxR T) 60 1769472 983040 65536 65536 102400 106496 0x320c841c390132704e0c07210c878301e430e0c39c072021c0790c82130324e790324c81300e409e708027240c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2249 : run (boxR T) 60 1966080 655360 131072 131072 98304 106496 0x2090c3832420c39c3210830e780c3830e7030e0c39e70c3830e40830e7020c39e030e0c39c0c383279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2250 : run (boxR T) 60 1900544 851968 65536 65536 98304 106496 0x304e04c139 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
