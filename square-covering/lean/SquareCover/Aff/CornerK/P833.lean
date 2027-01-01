import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2220 : run (boxR T) 60 1966080 1310720 131072 262144 90112 98304 0x204c13902708093024e409e0c382430e09c32090c3827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2221 : run (boxR T) 60 1835008 1835008 262144 262144 90112 98304 0x7041e0840701e09c2101c07827b03840e1c3041e0c390c107830e780e101c078270c10780e40870c3841e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
