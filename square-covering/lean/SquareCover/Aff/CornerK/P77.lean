import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p208 : run (boxS T true false) 60 147456 3801088 147456 131072 0 8192 0x30e0c3930e04c813241c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p209 : run (boxS T true false) 60 147456 4063232 147456 131072 0 4096 0x301e04c1079041c10780270241e70380e41c30e0c390780e03908270c3830e409e4132024c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p210 : run (boxS T true false) 60 147456 4063232 147456 131072 4096 8192 0x3021e0c0790c3830e70209c0827808270209e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
