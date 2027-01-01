import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2466 : run (boxR T) 60 1638400 1441792 65536 131072 147456 155648 0x80701e70401c39e0830e421c3204c390827908240c39c10878210c38327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2467 : run (boxR T) 60 1769472 1441792 65536 131072 147456 155648 0x70039e04c0390790c210783040e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2468 : run (boxR T) 60 1966080 1310720 131072 262144 147456 155648 0x1027038240e0c39e0c2107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2469 : run (boxR T) 60 1835008 1835008 262144 262144 147456 155648 0x20c07b0c3802700c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
