import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2531 : run (boxR T) 60 589824 1179648 65536 131072 188416 196608 0x301e009c3900e0393803930c38324e70c8430e0c930e0c39e0c840e0c930e0c39c0c87907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2532 : run (boxR T) 60 720896 1179648 65536 131072 188416 196608 0x3030e4e0c3800e7030e0c39e4c030e703209e03209c390024e79027 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2533 : run (boxR T) 60 655360 1441792 131072 131072 188416 196608 0xc872 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2534 : run (boxR T) 60 917504 1310720 131072 262144 188416 196608 0xc3830e7030e0c39e04c0e0039393b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2535 : run (boxR T) 60 786432 1835008 262144 262144 188416 196608 0x4e0b08324209c1087809070ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
