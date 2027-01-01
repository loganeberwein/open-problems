import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3099 : run (boxR T) 60 393216 131072 131072 131072 221184 229376 0x30e0c390420c39c10830e7810c3870430e1e70c07830e4103830e708430e0c39e04321c090879e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3100 : run (boxR T) 60 393216 393216 131072 131072 221184 229376 0xe0c3908270c3830e40e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3101 : run (boxR T) 60 131072 655360 131072 131072 221184 229376 0x107041e041c209027904c1078107041e70241c209027820908270380e40e09e410702409e02409c0e09038279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
