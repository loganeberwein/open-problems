import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4560 : run (boxR T) 60 983040 1441792 65536 131072 344064 352256 0x1e090c3830e7041c13830e4320c9e040e09c30e039082790c8241c13820907024e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4561 : run (boxR T) 60 589824 1638400 65536 65536 344064 352256 0x30e04c390c38270c3830e430e09e0c3830e4209c30e0908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4562 : run (boxR T) 60 589824 1769472 65536 65536 344064 352256 0x20c90c3830e70824320c39e0c38070e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
