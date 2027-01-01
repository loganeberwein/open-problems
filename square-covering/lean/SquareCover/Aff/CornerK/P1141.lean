import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3053 : run (boxR T) 60 786432 1835008 262144 262144 204800 212992 0x30e0c027b02409c0e039038327820390380e70c3832430e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3054 : run (boxR T) 60 1310720 1572864 262144 524288 204800 212992 0x20930e04209c07b0c38070ee04209c1087820930824ec2090708241e03830e4039c30e0c90c3830e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
