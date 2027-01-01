import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2558 : run (boxR T) 60 1572864 1572864 524288 524288 212992 221184 0x20b02e0c23b0c380e0b0c0780eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2559 : run (boxR T) 60 262144 262144 262144 262144 221184 229376 0xe01c07b04209c01e03901078041e78209080e70c090278308421e430241304e039e00e41c210c3879ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2560 : run (boxR T) 60 262144 786432 262144 262144 221184 229376 0x20930830e409e0b03832420c39c210c138130e78107038240e039ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
