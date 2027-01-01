import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5473 : run (boxR T) 60 65536 2031616 65536 65536 434176 442368 0x30e0c390c383041e70832420c9e0c380e430e0c39c1070e0c1079041c3807041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5474 : run (boxR T) 60 196608 1966080 65536 131072 434176 442368 0x209038270c380e430e0c39e0421c209038279038240e09c3041e0c390c107830e78210827038240e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
