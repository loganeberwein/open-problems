import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p217 : run (boxS T true false) 60 4276224 3538944 147456 131072 32768 40960 0xc83241c1078210704e70130e04c39e030e0c39c087801c390c8327030e41e410704e041c139c0701e041c1390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p218 : run (boxS T true false) 60 4571136 3276800 147456 131072 32768 36864 0x30e0c3907041e0c83241c107904c38130e704c138130e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
