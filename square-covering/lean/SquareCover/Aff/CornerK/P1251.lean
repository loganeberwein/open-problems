import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3343 : run (boxR T) 60 589824 393216 65536 131072 253952 262144 0x9027041e038240e09c20c908327902409c10780e09038270832420c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3344 : run (boxR T) 60 720896 393216 65536 131072 253952 262144 0x20907042039e0813241c1079041c20390c80e7813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3345 : run (boxR T) 60 917504 131072 131072 131072 253952 262144 0xe0390380e70c830e40c9e08240e039c30e0c390c832790c8324c38320c90827024e70c380c930e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
