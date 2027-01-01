import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4388 : run (boxR T) 60 655360 1179648 131072 131072 327680 335872 0x30e0c390c3830e70c3830e4301e0c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4389 : run (boxR T) 60 655360 1441792 131072 131072 327680 335872 0x20907041e0c3830e409c107904c13813041e7041c1078107041e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4390 : run (boxR T) 60 917504 1179648 131072 131072 327680 335872 0x10704e041c107904c813270c38130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
