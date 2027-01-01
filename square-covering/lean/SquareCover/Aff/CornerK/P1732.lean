import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4583 : run (boxR T) 60 1441792 1966080 131072 131072 344064 352256 0x320c9087041e08421c139041c1380701e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4584 : run (boxR T) 60 1638400 1114112 65536 65536 344064 352256 0xe0c390c3830e70c3830e430e0c39e0c382430e0c9c2090c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4585 : run (boxR T) 60 1638400 1245184 65536 65536 344064 352256 0x30e0c390c3830e70c3832430e0c39e0c82430e09c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
