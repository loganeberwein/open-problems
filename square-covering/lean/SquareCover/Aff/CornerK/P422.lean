import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1145 : run (boxS T true true) 60 3833856 4128768 294912 589824 8192 16384 0x90270824209e0824209c9024039c2090832782090380701e70e70430e0c39e0241c0907820902724107041e041c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1146 : run (boxS T true true) 60 4423680 4128768 294912 589824 8192 16384 0x30e10c38107041e70c09082780824209e430824209e041c209080e79e041c041e00907901078041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
