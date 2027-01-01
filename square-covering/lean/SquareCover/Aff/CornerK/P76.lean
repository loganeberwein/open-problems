import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p205 : run (boxS T true false) 60 2949120 2621440 589824 524288 57344 65536 0x30e0c39070c3830e41e0c3b0c38241c2107830384209ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p206 : run (boxS T true false) 60 4128768 2621440 589824 524288 57344 65536 0x30e0c9070c841e0c8241c13904c3830e70841c1381304e430e0c9e041c13b04c1381304e43209c1304e0c3908781304ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p207 : run (boxS T true false) 60 294912 3407872 294912 262144 0 8192 0x30e0c3930e0c3830e4c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
