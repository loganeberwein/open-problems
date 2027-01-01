import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2751 : run (boxR T) 60 262144 786432 262144 262144 155648 163840 0x4e04c390870c3830e421e082430e0c39c2090c3830e7b0c3830e4209c30e0c903830e782090c3832708243209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2752 : run (boxR T) 60 786432 262144 262144 262144 155648 163840 0x21070384209e0421c2090827b0c8324320c9c10781087084209ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
