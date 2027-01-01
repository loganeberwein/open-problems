import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5166 : run (boxR T) 60 131072 1310720 131072 262144 401408 409600 0x320c390c3832708243209e0c3824070e041c079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5167 : run (boxR T) 60 393216 1310720 131072 262144 401408 409600 0x1070c824e0c39041c383270841c138130e430e09e041c078301e41070e0c39c070e01c904c107813041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5168 : run (boxR T) 60 131072 1835008 131072 262144 401408 409600 0x210827041e0824209c090827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
