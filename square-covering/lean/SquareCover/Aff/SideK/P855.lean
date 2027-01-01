import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2474 : run (boxR T) 60 1441792 786432 131072 262144 155648 163840 0x7210c13809308324039e702409070840e0c139e040e0c10279c041c3830e79e000393907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2475 : run (boxR T) 60 1835008 524288 262144 524288 155648 163840 0x13080e421e0c107b03830e4039c301e01c903830e7832e0830ec20c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2476 : run (boxR T) 60 262144 1572864 262144 524288 155648 163840 0x20b08e009c0781072c301e02090827bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
