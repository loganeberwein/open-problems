import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4589 : run (boxR T) 60 1966080 1179648 131072 131072 344064 352256 0x20c39080e70c383041e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4590 : run (boxR T) 60 1966080 1441792 131072 131072 344064 352256 0x30e0c390270c3830e4209e08241c2108790c38304e70c84209c10878108702409e4213041e04c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4591 : run (boxR T) 60 1638400 1638400 65536 65536 344064 352256 0x70409e04c139080e701c38130e4130e09e0c82421c21079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
