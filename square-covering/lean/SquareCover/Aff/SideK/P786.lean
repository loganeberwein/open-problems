import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2273 : run (boxR T) 60 1703936 1441792 131072 131072 98304 106496 0x10721041c80e70240c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2274 : run (boxR T) 60 1900544 1114112 65536 65536 98304 106496 0x30e090430e09c10c382780701e70c3824101c07830e7010278407024209e0c39e021c0879e0430e09c10c0780e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2275 : run (boxR T) 60 1900544 1245184 65536 65536 98304 106496 0x701e0c39 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2276 : run (boxR T) 60 2031616 1179648 65536 131072 98304 106496 0x701e0c3908430e0c39c0e1041c10382780701e7810c38270430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2277 : run (boxR T) 60 1966080 1441792 131072 131072 98304 106496 0x1070421e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
