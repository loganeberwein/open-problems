import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5190 : run (boxR T) 60 196608 393216 65536 131072 409600 417792 0x10380e7080e430e0c079e080e430e09c20c3901c1078304e7901c3830e4209c30e04c390827821070c8241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5191 : run (boxR T) 60 327680 131072 65536 131072 409600 417792 0x30e0c390c83270c8241e0824209c21079083240e0c9c2108782108704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
