import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4580 : run (boxR T) 60 1245184 1703936 65536 131072 344064 352256 0x70409e0240e1c090c3879082421c209082781070841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4581 : run (boxR T) 60 1179648 1966080 131072 131072 344064 352256 0x30e0c390c38304e70830e40701e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4582 : run (boxR T) 60 1441792 1703936 131072 131072 344064 352256 0x908270409e08243209c0908790c382421c2090781304e701c07810870421e42107082421e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
