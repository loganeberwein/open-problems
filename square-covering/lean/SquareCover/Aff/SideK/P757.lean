import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2188 : run (boxR T) 60 1441792 262144 131072 262144 90112 98304 0x30e01c39030e70c380701e420c39e0c803272430e04c39c2090c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2189 : run (boxR T) 60 1179648 786432 131072 262144 90112 98304 0x1e0901c10783041e701072430e0409c9e013804e4209c0393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2190 : run (boxR T) 60 1441792 655360 131072 131072 90112 98304 0x2013240c9c3901327082409e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
