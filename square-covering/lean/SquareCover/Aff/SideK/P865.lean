import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2507 : run (boxR T) 60 655360 1310720 131072 262144 172032 180224 0x20321c3830e40139c320904c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2508 : run (boxR T) 60 851968 1179648 65536 131072 172032 180224 0x32130321e021c3930c840e039e0c84039c0c87907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2509 : run (boxR T) 60 983040 1179648 65536 131072 172032 180224 0x20c3939300e4c0e0c393830e0c3930c84e4e03830e4c30e0c938130e0c93084e4c213021e021c939087 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2510 : run (boxR T) 60 917504 1441792 131072 131072 172032 180224 0xc03278038327272 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2511 : run (boxR T) 60 786432 1835008 262144 262144 172032 180224 0x21087084e0b04c1382e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
