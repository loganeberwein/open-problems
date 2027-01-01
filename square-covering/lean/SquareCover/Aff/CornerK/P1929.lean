import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5101 : run (boxR T) 60 655360 1441792 131072 131072 393216 401408 0x9070824209e0824209c1079041c10782108704e7041c3830e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5102 : run (boxR T) 60 917504 1179648 131072 131072 393216 401408 0x130409e0409c1082790830e7041c0780827041e4093082409e0824c2090830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5103 : run (boxR T) 60 917504 1441792 131072 131072 393216 401408 0xe0c13901c078070e70c1078107080e409e430e04c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
