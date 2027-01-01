import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p836 : run (boxS T true false) 60 6782976 2621440 294912 524288 49152 57344 0x30e0c390c3830e70c3830e430e0c39e0c3830e42039c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p837 : run (boxS T true false) 60 7667712 2621440 589824 524288 49152 57344 0x107041e041c107b08241c30e0c390380e7810708241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p838 : run (boxS T true false) 60 8552448 2621440 294912 524288 49152 57344 0x1070e041c390c381070e702409e0c381070e430e041c39c09027b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
