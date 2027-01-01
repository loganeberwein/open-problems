import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4195 : run (boxR T) 60 1441792 1703936 131072 131072 311296 319488 0x9070241e0c382420c39c30e102790c381304e70241c0907832102708409e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4196 : run (boxR T) 60 1441792 1966080 131072 131072 311296 319488 0x30e04c390430e09c108780701e70c3830e4108701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4197 : run (boxR T) 60 1638400 1179648 65536 131072 311296 319488 0x107041e04209c107902409c382090c830e702409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
