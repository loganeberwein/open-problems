import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p726 : run (boxS T true true) 60 294912 3833856 294912 294912 24576 32768 0x107041e041c107907041c041e01079013804e78107010780824209e4024e0139e408241e0209079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p727 : run (boxS T true true) 60 294912 4423680 294912 294912 24576 32768 0x701e041c1079041c1078107041e701c078107041e41070401e0079e041c100780209e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
