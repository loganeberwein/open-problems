import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5134 : run (boxR T) 60 589824 65536 65536 65536 401408 409600 0xe0c390380e70c383041e41070209e02409c1038279e0c02780907041e430241e0c139c1070e0c3908421c107830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5135 : run (boxR T) 60 589824 196608 65536 65536 401408 409600 0x9080e7080e40e0c39e03830e430e009c39c32090c383279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5136 : run (boxR T) 60 720896 131072 65536 131072 401408 409600 0x10704209e0824209c203903830e79041c2090781070380e42039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
