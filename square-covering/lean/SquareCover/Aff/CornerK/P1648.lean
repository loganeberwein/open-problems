import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4365 : run (boxR T) 60 1900544 393216 65536 131072 327680 335872 0x108701e0409c10790c83241304e041c079c10c807278320c9041c0780701e7024320c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4366 : run (boxR T) 60 2031616 327680 65536 65536 327680 331776 0x2090270824209e0c8324209c0827904c38090708241e7009c380870e4093041e0824c2090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4367 : run (boxR T) 60 2031616 327680 65536 65536 331776 335872 0x13041e024c0902790c3830e7041c0780701e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
