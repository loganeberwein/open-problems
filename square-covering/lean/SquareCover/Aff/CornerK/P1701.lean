import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4500 : run (boxR T) 60 1769472 1703936 65536 131072 335872 344064 0x93041e04c390c138327041c38243209e08241c108790c380e430e0c9c3209027810c8270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4501 : run (boxR T) 60 1638400 1966080 65536 131072 335872 344064 0x210870421e041c0790824320c39c10830e7820c390870830e421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
