import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3522 : run (boxR T) 60 262144 262144 262144 262144 270336 278528 0x30e0c390c3830e70c83243209e0c38324209c209087b0841c2107810704ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3523 : run (boxR T) 60 131072 786432 131072 262144 270336 278528 0x393030e4e082409c3209027904c381304e7030e4c09382090270841e430e0c39e0c3824209c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3524 : run (boxR T) 60 393216 655360 131072 131072 270336 278528 0x130e041c1390c3830e70c3830e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
