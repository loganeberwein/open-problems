import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3528 : run (boxR T) 60 655360 262144 131072 262144 270336 278528 0x107041e041c1079041c107810704e7041c3830e4304e01c39e04c3830e430e0c39c130e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3529 : run (boxR T) 60 917504 131072 131072 131072 270336 278528 0x209038270c83241e0824209c209079082409c1381087041e7041c107810704e4130e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
