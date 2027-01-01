import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5452 : run (boxR T) 60 1769472 917504 65536 131072 434176 442368 0x1070241e00e41c30e0c39080e790c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5453 : run (boxR T) 60 1966080 786432 131072 262144 434176 442368 0xe039080e70c38304e430e0c39e0824209c0e0c39080e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5454 : run (boxR T) 60 65536 1114112 65536 65536 434176 442368 0x30e0c1390c830e7083240c9e0c13830e430e0c39c1070e041c090279041c381302409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
