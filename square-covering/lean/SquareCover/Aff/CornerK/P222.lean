import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p596 : run (boxS T true false) 60 7667712 1572864 589824 524288 24576 32768 0x320c90c832700e4039e0c8324320c9c03900e7b0830e420c39c30e0c390c3830e7820c390830e70c3830e430e0c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p597 : run (boxS T true false) 60 8552448 1572864 294912 524288 24576 32768 0x107041e041c1079041c1078107041e70c3830e430e0c39e041c1078107041e4107041e041c1079c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
