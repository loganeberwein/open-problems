import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4991 : run (boxR T) 60 1441792 655360 131072 131072 385024 393216 0x10704e0c39041c10781070e70c13830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4992 : run (boxR T) 60 1376256 917504 65536 131072 385024 393216 0x107041e024209c0908279024209c1082782090708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4993 : run (boxR T) 60 1507328 917504 65536 131072 385024 393216 0x90270409e08242039c209083279082421c09087820907038241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4994 : run (boxR T) 60 1703936 131072 131072 131072 385024 393216 0x203908270c3830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
