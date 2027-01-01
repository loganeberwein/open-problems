import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4420 : run (boxR T) 60 2031616 2031616 65536 65536 327680 335872 0x20c1027901c3830e70c10780870e410704209e03841c1079e00e4c210c87820902704e4304e04c39c070e04c1390c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4421 : run (boxR T) 60 131072 262144 131072 262144 335872 344064 0x30e0c390c38070e70c8324320c9e0c3830e4320c9c30e0c390c827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4422 : run (boxR T) 60 393216 131072 131072 131072 335872 344064 0x1304e04c13908270c3830e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
