import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5016 : run (boxR T) 60 131072 1310720 131072 262144 385024 393216 0x2090c3830e7082420c39e0c3830e430e01c079c30e0c390c027830209e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5017 : run (boxR T) 60 393216 1310720 131072 262144 385024 393216 0x20c390c3830e70830e430e0c39e0c3830e40701e041c1079c30e0c390c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
