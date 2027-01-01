import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5156 : run (boxR T) 60 1638400 720896 65536 65536 401408 409600 0x87209041c21078209070209e7084087209e0824027021e0209c39c09083279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5157 : run (boxR T) 60 1769472 589824 65536 65536 401408 409600 0x20c390c380701e70830e430e01c079e0c381304e430e09c30e04c1390c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
