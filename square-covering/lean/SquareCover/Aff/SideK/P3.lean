import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p11 : run (boxS T false false) 60 262144 1310720 262144 262144 16384 24576 0x10703240c9e041c2039080e79041c0c903278107080e42039e72 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p12 : run (boxS T false false) 60 262144 1835008 262144 262144 16384 24576 0x2108703240c9e041c32010790c8041e7908421c0c9032781070c804e42039e72 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p13 : run (boxS T false false) 60 786432 1572864 262144 524288 16384 24576 0x3038240e09e0c0e0903827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
