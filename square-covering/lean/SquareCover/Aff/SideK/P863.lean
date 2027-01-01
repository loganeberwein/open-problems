import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2500 : run (boxR T) 60 262144 524288 262144 524288 172032 180224 0x3024e083241c13b0824209c20938130ee0c382c30e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2501 : run (boxR T) 60 786432 262144 262144 262144 172032 180224 0x20b082e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2502 : run (boxR T) 60 655360 786432 131072 262144 172032 180224 0x21021c870e04c1381304e4c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2503 : run (boxR T) 60 917504 786432 131072 262144 172032 180224 0x2103830e420c39c3210c138327810c383270209e7084082702039e0209c9e0c30e04c1393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
