import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3746 : run (boxR T) 60 1179648 131072 131072 131072 286720 294912 0x102704e01c801e4130e01c1079c103279041c38320c390c830e703241e7041c10827807041e41308241e04c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3747 : run (boxR T) 60 1179648 393216 131072 131072 286720 294912 0x90270e0c80e432039c090279041c383203908270241e70c13807041e413041e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
