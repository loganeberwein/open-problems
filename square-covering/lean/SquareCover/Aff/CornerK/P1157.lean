import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3094 : run (boxR T) 60 1835008 1572864 262144 524288 212992 221184 0x2108270241e084209c090827b0824209c2090278209087041ee024c2093830ec13082409e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3095 : run (boxR T) 60 65536 65536 65536 65536 221184 229376 0x30e0904c13830e7041c38301e4107041e0c10879e03830409e430e0139c1070e0c390241c078279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
