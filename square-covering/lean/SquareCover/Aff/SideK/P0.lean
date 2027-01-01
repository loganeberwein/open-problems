import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p0 : run (boxS T false false) 60 262144 262144 262144 262144 16384 24576 0x30e0901304e7021087240824c9e08430e0209c08279c202108790c8082708242039e7932 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1 : run (boxS T false false) 60 262144 786432 262144 262144 16384 24576 0x107032409e041c2039080e79041c0902783080e420210879e72 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2 : run (boxS T false false) 60 655360 262144 131072 262144 16384 24576 0x20901304e70382404c139e08430e021c0879c210c38087021e793 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
