import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5142 : run (boxR T) 60 917504 786432 131072 262144 401408 409600 0x20c90c3830e7082420c9e0c3830e430e0c39c30e0c0790c38304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5143 : run (boxR T) 60 1179648 131072 131072 131072 401408 409600 0x130824e0824c209027903830e7082409c082782108270209e4304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5144 : run (boxR T) 60 1179648 393216 131072 131072 401408 409600 0x210704e0c390c383240e0c39c0c3832783210c3830e70321e7084c13830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
