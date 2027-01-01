import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p203 : run (boxS T true false) 60 884736 2883584 294912 262144 57344 65536 0x30e0c390209c0e0908278070824209e700e0c39c30e0c390c3832780c380e70c3830e4320c9e430e0c39320824c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p204 : run (boxS T true false) 60 1769472 2621440 589824 524288 57344 65536 0x10380e70380e430e0c39e0c380e4209c0c93b041c2138304e41c30e1078103830e70c107830e430e0c9ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
