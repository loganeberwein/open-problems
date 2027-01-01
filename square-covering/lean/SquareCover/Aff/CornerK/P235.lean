import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p635 : run (boxS T true false) 60 5677056 2686976 73728 65536 0 4096 0xe0c390c3830e70c3830e4321e0c07830409e4130e02409c0939c130e02409c093939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p636 : run (boxS T true false) 60 5677056 2818048 73728 65536 0 4096 0x1070840e0c39e0c3830e430e0c39c30e0c390c078070409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
