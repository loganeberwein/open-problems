import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5160 : run (boxR T) 60 1900544 589824 65536 65536 401408 409600 0x20c390c380701e70830e430e01c079e0c381304e430e09c30e04c1390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5161 : run (boxR T) 60 1900544 720896 65536 65536 401408 409600 0x90270824209e082430e0c39c04e01390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5162 : run (boxR T) 60 2031616 655360 65536 131072 401408 409600 0x10270409e082420c39c20903830e790830e430e0c39c20c390c380701e7830e04c1390c38270c381304e430e09e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
