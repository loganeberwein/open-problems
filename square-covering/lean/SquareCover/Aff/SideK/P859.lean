import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2487 : run (boxR T) 60 786432 524288 262144 524288 163840 172032 0x209c08780c872701e0c1381304e4c1304e04c1393b0c138130e0c390270c3832409ee080ec20bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2488 : run (boxR T) 60 1310720 262144 262144 262144 163840 172032 0xc07b082e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2489 : run (boxR T) 60 1179648 786432 131072 262144 163840 172032 0x3904c203900e780e0c9080e70c84304e0241c39e70432103830e701070e0c9e030e09c08279e04c04c393b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
