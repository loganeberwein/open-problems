import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2504 : run (boxR T) 60 1310720 524288 262144 524288 172032 180224 0x20c3930c3830e4e0b0c07807021e40e0c139c072104c093820390270c383240e0c1079e780ee0830ec23b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2505 : run (boxR T) 60 1835008 524288 262144 524288 172032 180224 0x30e0390c8270c3830e4209e08241c107b0c38241c320907830ee0c80ec20c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2506 : run (boxR T) 60 262144 1572864 262144 524288 172032 180224 0x30e0b0c8e0810c832701ec01e021c10827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
