import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5455 : run (boxR T) 60 65536 1245184 65536 65536 434176 442368 0x30e041c10790c3813041e70832420c9e0c1078304e43041e0c39c10704e041c090279041c3810702409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5456 : run (boxR T) 60 196608 1179648 65536 131072 434176 442368 0xe039038270c13830e430e0c39e0824209c30e0390c380e7903824209c30e0c390c380e7820908270380e40e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
