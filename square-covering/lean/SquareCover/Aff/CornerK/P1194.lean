import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3195 : run (boxR T) 60 1310720 1572864 262144 524288 229376 237568 0x701e04209c210827b01c078210827040e09ee0241c209078107041ec0e03908270c380e40e039e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3196 : run (boxR T) 60 1835008 1572864 262144 524288 229376 237568 0x2090c382708243209e0824c0907b0241c1078090708409ee0c38301ec304e01c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3197 : run (boxR T) 60 65536 131072 65536 131072 237568 245760 0x1304e0830e409c20c13902790c3810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
