import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4001 : run (boxR T) 60 1769472 196608 65536 65536 303104 311296 0x30e0390c3830e70c3830e407041e0c39e082430e0c9c2090c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4002 : run (boxR T) 60 1638400 393216 65536 131072 303104 311296 0x320c390c830e702409e038240e09c320c390c830e790c830e4320c39c0902780e09038270c830e432039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
