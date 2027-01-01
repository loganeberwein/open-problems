import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2159 : run (boxR T) 60 1376256 131072 65536 131072 90112 98304 0x107041e0c10790c380e41c0c907820c930c380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2160 : run (boxR T) 60 1507328 131072 65536 131072 90112 98304 0xc38070e720240832701e030e0c39c083279c0c80727904c20c93804c90270c380930e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
