import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3768 : run (boxR T) 60 1703936 786432 131072 262144 286720 294912 0xe090c38270c380e430e039e0c382410701e01c39c30e03901c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3769 : run (boxR T) 60 1966080 786432 131072 262144 286720 294912 0x30e0c90c3830e70c82430e09e041c10780701e4304e04c1079c070e0c3904c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3770 : run (boxR T) 60 131072 1179648 131072 131072 286720 294912 0x20907041e08241c0c390790c38130e704c1380c39070830e41e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
