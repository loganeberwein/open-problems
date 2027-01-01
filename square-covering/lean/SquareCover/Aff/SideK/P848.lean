import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2452 : run (boxR T) 60 786432 524288 262144 524288 147456 155648 0x20c383242039c32103830e7b04c0e0c390780c3830e70209ee080ec0824e0cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2453 : run (boxR T) 60 1310720 262144 262144 262144 147456 155648 0x1072040e0c39c0c827b008272e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2454 : run (boxR T) 60 1179648 786432 131072 262144 147456 155648 0x107204c1381304e4c130e0c393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2455 : run (boxR T) 60 1441792 655360 131072 131072 147456 155648 0x930e4c30e0c39390703830e4c32138321304e4e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
