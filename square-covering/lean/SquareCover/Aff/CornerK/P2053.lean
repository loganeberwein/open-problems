import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5420 : run (boxR T) 60 65536 851968 65536 65536 434176 442368 0x20c3903830e702430e0c39e03830e430e0c079c30e0c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5421 : run (boxR T) 60 65536 983040 65536 65536 434176 442368 0x320c390c830e7032409e0c3830e430e039c1070e0c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5422 : run (boxR T) 60 196608 917504 65536 131072 434176 442368 0x20908270c380e40e09e0824320c39c20908279080e41c20c390c830e780e039070c830e40e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
