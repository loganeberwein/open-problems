import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2463 : run (boxR T) 60 1441792 1441792 131072 131072 147456 155648 0x2700079e0830e409c0c39390c0383009e78090383021e700270e09e701c3809304e4009c0c878072701e09e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2464 : run (boxR T) 60 1310720 1835008 262144 262144 147456 155648 0x107204009c39c027b021027802701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2465 : run (boxR T) 60 1703936 1179648 131072 131072 147456 155648 0x3041e039038270c8130e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
