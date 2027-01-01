import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4726 : run (boxR T) 60 1638400 393216 65536 131072 360448 368640 0x30e0c390c38324209c0c3830e7832108270320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4727 : run (boxR T) 60 1769472 393216 65536 131072 360448 368640 0x3210c3830e70430e0c9e0430e0c39c39024c30e0c39380e03930c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4728 : run (boxR T) 60 1966080 131072 131072 131072 360448 368640 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
