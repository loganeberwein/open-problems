import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4085 : run (boxR T) 60 1769472 1966080 65536 131072 303104 311296 0x20908270c10780e43041e039e041c2108790c82421c0e09038782107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4086 : run (boxR T) 60 1900544 1638400 65536 65536 303104 311296 0x130e0841c3903270c3830e409e0c3824130e01c39c2090c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4087 : run (boxR T) 60 1900544 1769472 65536 65536 303104 311296 0x870421e01c0790c8243209c2107810870e704c383240701e0c9e0c3830e4320c9c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
