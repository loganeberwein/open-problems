import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2574 : run (boxR T) 60 262144 1572864 262144 524288 237568 245760 0x30e0c10387b01c107809083270ee040e09c070e1041c387830e0c390c3830e7041c8243209ec0c9032720209c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2575 : run (boxR T) 60 786432 1572864 262144 524288 237568 245760 0x3082e0c380ec070e04c203900e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2576 : run (boxR T) 60 1572864 1572864 524288 524288 237568 245760 0x230e03b02c0b82308ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2577 : run (boxR T) 60 262144 524288 262144 524288 245760 253952 0x2090270e02409c3b01382e04c8241c1381070ec1304e3b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
