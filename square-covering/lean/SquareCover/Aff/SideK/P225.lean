import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p646 : run (boxS T true false) 60 4866048 3538944 147456 131072 36864 40960 0x41c0e03908781070380e41e7030e0c390c3830e70c078301e4304e0c39e0c3830e40e039c13041e0c10790c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p647 : run (boxS T true false) 60 5160960 3276800 147456 131072 32768 36864 0x107041e041c107904c107813041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
