import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2501 : run (boxR T) 60 1507328 1966080 65536 131072 122880 131072 0x103270409e0832430e09c090c38790c3830e421c30e0c390781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2502 : run (boxR T) 60 1638400 1179648 65536 131072 122880 131072 0x40c39c0c87808701e70070e0c39e030e0c9c0c8790c04c13938093084e04c39304c380701e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2503 : run (boxR T) 60 1769472 1114112 65536 65536 122880 131072 0x21087041e0c00e4c2093939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
