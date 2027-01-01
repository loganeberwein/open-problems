import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p825 : run (boxS T true false) 60 5603328 2621440 294912 524288 40960 49152 0x107041e0c10790c107830e7041c1078107041e4107041e041c1079e0c3830e430e0c39c10704e04c1390c8327b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p826 : run (boxS T true false) 60 6193152 2621440 294912 524288 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
