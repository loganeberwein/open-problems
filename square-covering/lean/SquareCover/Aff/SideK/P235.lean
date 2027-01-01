import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p674 : run (boxS T true false) 60 8847360 3670016 589824 524288 40960 49152 0xc387030e1e430e0c39c030e039c0c3830e790c3830e7b0030e0c39c390c38130e7030e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p675 : run (boxS T true false) 60 4866048 3276800 147456 131072 49152 53248 0x1c0879041c0e1078107041e700c380e7030e0c39e430e039038270c3830e4320c9e0841c30e0390879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
