import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p993 : run (boxS T true true) 60 8110080 4276224 147456 147456 16384 24576 0x2090700907810708421e420139e0810702409e420139c209082720810724204c9c107904c82107279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p994 : run (boxS T true true) 60 8110080 4571136 147456 147456 16384 24576 0x9082701078107024209e4041e041c2090879e083041e42041c090279c0902720824209c9024209c8201c908107270e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
