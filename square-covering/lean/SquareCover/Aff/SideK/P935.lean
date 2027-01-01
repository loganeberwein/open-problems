import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2699 : run (boxR T) 60 262144 262144 262144 262144 417792 425984 0xe0390c07830e70c1078304e430e0c39e0841c10780701e42093208409c9c320c93b084c3824320c9c20938130ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2700 : run (boxR T) 60 65536 655360 65536 131072 417792 425984 0xe0390c3830e70c3830e4130e0c39e0c3830e430e0c9c30e0c90c82790c84c0e0c393803930c3830e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
