import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5148 : run (boxR T) 60 1179648 786432 131072 262144 401408 409600 0x30e0c390383270c830e430e0c39e0c38070e41027041e041c10879c30e0c3901c07810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5149 : run (boxR T) 60 1376256 655360 65536 131072 401408 409600 0x70e041c07902420c9c108278209087082421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5150 : run (boxR T) 60 1507328 655360 65536 131072 401408 409600 0x1087041e04209c10279009c824107041e041c079c20901c8070e7830e0c39041c07807270830e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
