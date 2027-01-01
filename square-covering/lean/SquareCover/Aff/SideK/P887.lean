import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2578 : run (boxR T) 60 786432 524288 262144 524288 245760 253952 0x203b0c108278210c38270840e1ee01c0e0c390832780907024ec2093084e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2579 : run (boxR T) 60 1572864 524288 524288 524288 245760 253952 0xb02e0c3832c30e0bb0c3823080eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2580 : run (boxR T) 60 262144 1572864 262144 524288 245760 253952 0x1070e041c1027b0c10780908270ee08430e00279c20908327830e0c090279080e70c832430e0c9ec13204209c07bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
