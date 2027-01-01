import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4563 : run (boxR T) 60 720896 1638400 65536 65536 344064 352256 0x70e04c1390c3830e70c381304e430e0c9e0c38130e4209c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4564 : run (boxR T) 60 720896 1769472 65536 65536 344064 348160 0x87024209e01c080e7908243209c209380e0908270c382409e702409c382090830e708241e430e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4565 : run (boxR T) 60 720896 1769472 65536 65536 348160 352256 0x107041e009c1027904c382090270e708130e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
