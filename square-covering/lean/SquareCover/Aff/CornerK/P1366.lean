import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3653 : run (boxR T) 60 2064384 65536 32768 65536 282624 286720 0x30e0c3908270430e0c39e0c83240e039c10c3830e7904c138130824e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3654 : run (boxR T) 60 2031616 196608 65536 65536 278528 286720 0x320901c3830e7082430e0c39e082430e0c39c210c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3655 : run (boxR T) 60 1966080 393216 131072 131072 278528 286720 0x304e04c0790421c0780701e704c07830e4070e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
