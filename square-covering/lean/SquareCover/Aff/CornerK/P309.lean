import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p845 : run (boxS T true false) 60 6193152 2621440 294912 524288 57344 65536 0x304e0c390c3830e7041c1078107041e413041e0c1079e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p846 : run (boxS T true false) 60 6782976 2621440 294912 524288 57344 65536 0x30e0c390c3830e70c3830e430e0c39e0380e4209c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p847 : run (boxS T true false) 60 7667712 2621440 589824 524288 57344 65536 0x107041e041c107b08241c30e0c39080e781070241ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
