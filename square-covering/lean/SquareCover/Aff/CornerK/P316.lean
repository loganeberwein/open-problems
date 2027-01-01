import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p865 : run (boxS T true false) 60 4939776 3801088 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p866 : run (boxS T true false) 60 4866048 3801088 147456 131072 4096 8192 0x30e0c390c3830e70c3830e43041e0c0279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p867 : run (boxS T true false) 60 4792320 4063232 73728 131072 0 4096 0x107041e0c381304e430e0c39c30e04c1390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
