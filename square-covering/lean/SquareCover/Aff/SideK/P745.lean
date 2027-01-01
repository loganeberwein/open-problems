import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2153 : run (boxR T) 60 393216 1966080 131072 131072 81920 90112 0x2090832720824209c0902790832420c9c807209041c80727270e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2154 : run (boxR T) 60 655360 1179648 131072 131072 81920 90112 0x1e0c3901087870241c80e1082708132409e410272024209c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
